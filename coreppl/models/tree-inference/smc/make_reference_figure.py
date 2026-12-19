"""Reference figure for the Motivating Example (Challenges section): the primates data and
the MrBayes reference posterior and normalizing constant.

  (a) the alignment, 12 taxa x 898 sites, constant sites faded
  (b) the MrBayes posterior: the topologies covering 99.8% of the posterior mass
  (c) MrBayes stepping-stone log Z against run length, 30 runs per length

Inputs (relative to this directory):
  mrbayes/primates_mcmc.nex            alignment
  mrbayes/primates_mcmc.nex.trprobs    topology posterior from the MCMC sample (not SS)
  results/mrbayes-ss/primates/ss/ngen*/rep*/meta.json   stepping-stone log Z

Output, one file per panel (combine them as subfigures in LaTeX), in figures/:
  primates_alignment.{pdf,png}   primates_posterior_trees.{pdf,png}   primates_logz_reference.{pdf,png}

Usage, from the repository root:  python3 coreppl/models/tree-inference/smc/make_reference_figure.py
"""
import glob
import json
import os
import re

import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt                # noqa: E402
from matplotlib.colors import to_rgb           # noqa: E402

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
NEX = os.path.join(SCRIPT_DIR, 'mrbayes', 'primates_mcmc.nex')
TRPROBS = NEX + '.trprobs'
SS_DIR = os.path.join(SCRIPT_DIR, 'results', 'mrbayes-ss', 'primates', 'ss')
REF_NGEN = 1000000
OUT_DIR = os.path.join(SCRIPT_DIR, 'figures')
N_TREES = 3

BASE_COL = {'A': '#009E73', 'C': '#0072B2', 'G': '#E69F00', 'T': '#CC79A7'}
OTHER_COL = '#d9d9d9'
HIGHLIGHT = 'Saimiri'
C_HI = '#D55E00'
C_INK = '#222222'
C_MB = '#444444'
# leaf order used to sort children, so the trees and the alignment read the same way
ORDER = ['Lemur', 'Tarsius', 'Saimiri', 'M_sylvanus', 'M_fascicularis', 'M_mulatta',
         'M_fuscata', 'Hylobates', 'Pongo', 'Gorilla', 'Pan', 'Homo']


def pretty(name):
    return name.replace('M_', 'M. ')


# ----------------------------------------------------------------------------- inputs
def read_alignment():
    text = open(NEX).read()
    block = re.search(r'matrix\s*(.*?)\s*;', text, re.S | re.I).group(1)
    rows = [ln.split() for ln in block.splitlines() if ln.strip()]
    return {name: seq.upper() for name, seq in rows}


def parse_newick(s, names):
    """'((1,2),3)' -> nested tuples of taxon names."""
    pos = 0

    def node():
        nonlocal pos
        if s[pos] == '(':
            pos += 1
            kids = [node()]
            while s[pos] == ',':
                pos += 1
                kids.append(node())
            assert s[pos] == ')'
            pos += 1
            return tuple(kids)
        m = re.match(r'[^,()]+', s[pos:])
        pos += m.end()
        return names[m.group(0).strip()]
    return node()


def read_topologies():
    text = open(TRPROBS).read()
    names = dict(re.findall(r'^\s*(\d+)\s+([A-Za-z_]+)[,;]?\s*$',
                            text.split('translate', 1)[1].split(';', 1)[0], re.M))
    trees = []
    for p, nwk in re.findall(r'tree tree_\d+ \[p = ([\d.]+), P = [\d.]+\] = \[&W [\d.]+\] (.*);',
                             text):
        trees.append((float(p), parse_newick(nwk.replace(' ', ''), names)))
    return trees


def read_ss():
    out = {}
    for d in glob.glob(os.path.join(SS_DIR, 'ngen*')):
        vals = []
        for f in glob.glob(os.path.join(d, '*', 'meta.json')):
            m = json.load(open(f))
            if m.get('status') == 'ok' and m.get('logz') is not None:
                vals.append(m['logz'])
        if vals:
            out[int(os.path.basename(d)[4:])] = np.array(vals)
    return dict(sorted(out.items()))


# ----------------------------------------------------------------------------- trees
def leaves(t):
    return [t] if isinstance(t, str) else [x for k in t for x in leaves(k)]


def sort_tree(t):
    if isinstance(t, str):
        return t
    kids = [sort_tree(k) for k in t]
    return tuple(sorted(kids, key=lambda k: min(ORDER.index(x) for x in leaves(k))))


def height(t):
    return 0 if isinstance(t, str) else 1 + max(height(k) for k in t)


def draw_tree(ax, t, title, p, H):
    """Rectangular cladogram, root on the left, leaves aligned on the right."""
    t = sort_tree(t)
    order = leaves(t)
    ypos = {name: -i for i, name in enumerate(order)}

    def centre(node):
        if isinstance(node, str):
            return ypos[node]
        ys = [centre(k) for k in node]
        return (min(ys) + max(ys)) / 2

    def rec(node, x):
        """Draw the subtree whose root sits at depth x; return its y."""
        ys = []
        for k in node:
            yk = centre(k)
            ys.append(yk)
            if isinstance(k, str):
                hi = k == HIGHLIGHT
                col = C_HI if hi else C_INK
                ax.plot([x, H], [yk, yk], color=col, lw=1.6 if hi else 0.9,
                        solid_capstyle='butt')
                ax.text(H + 0.25, yk, pretty(k), va='center', ha='left', fontsize=6.5,
                        color=col, style='italic', fontweight='bold' if hi else 'normal')
            else:
                ax.plot([x, x + 1], [yk, yk], color=C_INK, lw=0.9)
                rec(k, x + 1)
        ax.plot([x, x], [min(ys), max(ys)], color=C_INK, lw=0.9)
        return centre(node)

    yr = rec(t, 0)
    ax.plot([-0.5, 0], [yr, yr], color=C_INK, lw=0.9)
    ax.set_xlim(-0.6, H + 7.2)
    ax.set_ylim(-len(order) + 0.4, 1.6)
    ax.axis('off')
    # title and posterior probability above the tree
    ax.text(-0.5, 1.2, '%s ($p = %.2f$)' % (title, p), fontsize=8, va='center', ha='left',
            color=C_INK)


# ----------------------------------------------------------------------------- figure
def main():
    plt.rcParams.update({'font.family': 'serif', 'font.size': 9, 'axes.labelsize': 9,
                         'xtick.labelsize': 8, 'ytick.labelsize': 8,
                         'mathtext.fontset': 'dejavuserif'})
    aln = read_alignment()
    trees = read_topologies()
    ss = read_ss()

    names = leaves(sort_tree(trees[0][1]))
    seqs = [aln[n] for n in names]
    L = len(seqs[0])
    cols = list(zip(*seqs))
    variable = np.array([len(set(c) & set('ACGT')) > 1 for c in cols])
    img = np.ones((len(names), L, 3))
    for i, s in enumerate(seqs):
        for j, b in enumerate(s):
            rgb = np.array(to_rgb(BASE_COL.get(b, OTHER_COL)))
            img[i, j] = rgb if variable[j] else 0.25 * rgb + 0.75
    print('alignment: %d taxa x %d sites, %d variable' % (len(names), L, variable.sum()))

    # (a) data
    fig, ax = plt.subplots(figsize=(7.0, 1.7))
    ax.imshow(img, aspect='auto', interpolation='nearest')
    ax.set_yticks(range(len(names)))
    ax.set_yticklabels([pretty(n) for n in names], fontsize=6.5, style='italic')
    ax.set_xlabel('alignment site', labelpad=1)
    ax.tick_params(length=2, pad=1)
    for sp in ax.spines.values():
        sp.set_visible(False)
    handles = [plt.Rectangle((0, 0), 1, 1, color=c) for c in BASE_COL.values()]
    ax.legend(handles, list(BASE_COL), ncol=4, fontsize=7, frameon=False, handlelength=0.9,
              columnspacing=0.8, loc='lower right', bbox_to_anchor=(1.0, 1.0), borderaxespad=0.1)
    save(fig, 'primates_alignment')

    # (b) posterior topologies
    fig, axes = plt.subplots(1, N_TREES, figsize=(5.0, 2.7), gridspec_kw=dict(wspace=0.05))
    labels = ['MAP', '2nd', '3rd']
    H = max(height(u) for _, u in trees[:N_TREES])
    for k, (p, t) in enumerate(trees[:N_TREES]):
        draw_tree(axes[k], t, labels[k], p, H)
    save(fig, 'primates_posterior_trees')

    # (c) normalizing constant
    fig, ax = plt.subplots(figsize=(2.4, 2.7))
    ref = ss[REF_NGEN]
    mu, sd = ref.mean(), ref.std(ddof=1)
    rng = np.random.default_rng(0)
    for g, v in ss.items():
        x = g * 10 ** rng.uniform(-0.06, 0.06, len(v))
        ax.scatter(x, v, s=6, color=C_MB, alpha=0.55, lw=0, zorder=3)
        ax.plot([g / 1.25, g * 1.25], [np.median(v)] * 2, color=C_INK, lw=1.2, zorder=4)
    ax.axhline(mu, color=C_HI, lw=0.9, ls='--', zorder=2)
    ax.text(1.0e5, mu - 8, 'reference', fontsize=7, color=C_HI, va='top')
    ax.set_xscale('log')
    ax.set_xlabel('MrBayes generations')
    ax.set_ylabel('stepping-stone $\log Z$', labelpad=1)
    for sp in ('top', 'right'):
        ax.spines[sp].set_visible(False)
    ax.grid(axis='y', alpha=0.15, ls='--')
    save(fig, 'primates_logz_reference')

    print('reference log Z (ngen=%d, %d runs): %.2f +- %.2f' % (REF_NGEN, len(ref), mu, sd))
    print('topologies:', ', '.join('%.3f' % p for p, _ in trees[:N_TREES]))


def save(fig, name):
    os.makedirs(OUT_DIR, exist_ok=True)
    for ext in ('pdf', 'png'):
        fig.savefig(os.path.join(OUT_DIR, name + '.' + ext), dpi=220, bbox_inches='tight')
    plt.close(fig)
    print('saved', os.path.join(OUT_DIR, name + '.pdf'))


if __name__ == '__main__':
    main()
