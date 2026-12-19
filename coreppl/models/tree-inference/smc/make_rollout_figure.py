#!/usr/bin/env python3
"""Worked example of the rollout lookahead on the paper's four-taxon data.

Draws figures/rollout_lookahead_{a..e}.pdf, one PDF per subfigure and no
captions (they live in the LaTeX): one SMC step on the sequences of the paper's
Table "Species and their genetic sequences" (L1..L4, 15 sites).

  a  the sampled merge (L2, L4) of particle A and its weight
  b  the first imagined merge of A's rollout, with the candidate pairs it scored
  c  the second imagined merge and the resulting psi
  d  three particles that sampled different pairs, each with its rollout
  e  the share of the resampled population each gets with and without psi

Every number in the figure is computed here. The likelihood is JC69 with
Felsenstein pruning, and the rollout mirrors predictW / closestPairs /
lookDeltas in models/coalescent-original-lookahead.dppl (cache = 0, ages = 0,
tail = 0, uniform pair proposal, beta = 1).

This script runs no CorePPL model.
"""
import argparse
import itertools
import os
import shutil

import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
FIG_DIR = os.path.join(SCRIPT_DIR, 'figures')

# ── the example ───────────────────────────────────────────────────────────────
SEQS = {'L1': 'CAAGTACATTACCCT',
        'L2': 'CAAGTACAAAAGGGT',
        'L3': 'CTTGTACAATACCCT',
        'L4': 'CAAGTACACCAGGGT'}
AGE_1 = 0.1                           # the age sampled in the paper's example
LOOK_N = 3                            # rollout horizon (2 merges are left)
M = 2                                 # candidate pairs scored per imagined merge
LOOK_DELTAS = [0.01, 0.03, 0.1, 0.3]  # as lookDeltas in the model
PARTICLES = [('A', ('L2', 'L4')), ('B', ('L1', 'L3')), ('C', ('L1', 'L2'))]
LEAF_RANK = {'L1': 0, 'L3': 1, 'L2': 2, 'L4': 3}   # preferred left-to-right order

NUC = {c: i for i, c in enumerate('ACGT')}
N_SITES = len(SEQS['L1'])


# ── JC69 pruning ──────────────────────────────────────────────────────────────
def jc(t):
    e = np.exp(-4.0 * t / 3.0)
    p = np.full((4, 4), (1.0 - e) / 4.0)
    np.fill_diagonal(p, (1.0 + 3.0 * e) / 4.0)
    return p


def leaf(name):
    msg = np.zeros((N_SITES, 4))
    for s, c in enumerate(SEQS[name]):
        msg[s, NUC[c]] = 1.0
    return dict(name=name, age=0.0, msg=msg, tot=N_SITES * np.log(0.25),
                leaves=[name], kids=None, kind='leaf', level=0)


def merge(a, b, age):
    """Parent of roots a, b at `age`, and the incremental log-likelihood."""
    msg = (a['msg'] @ jc(age - a['age']).T) * (b['msg'] @ jc(age - b['age']).T)
    tot = float(np.log(0.25 * msg.sum(axis=1)).sum())
    node = dict(name=None, age=age, msg=msg, tot=tot, leaves=a['leaves'] + b['leaves'],
                kids=(a, b))
    return node, tot - a['tot'] - b['tot']


HAMMING = {(a, b): sum(x != y for x, y in zip(SEQS[a], SEQS[b]))
           for a in SEQS for b in SEQS}


def clade_dist(a, b):
    """Average-linkage Hamming distance between two roots."""
    return float(np.mean([HAMMING[x, y] for x in a['leaves'] for y in b['leaves']]))


# ── the rollout (predictW) ────────────────────────────────────────────────────
def rollout(forest, max_age, depth, m):
    """Greedy rollout. Returns psi and one record per imagined merge."""
    psi, steps = 0.0, []
    for level in range(depth):
        if len(forest) < 2:
            break
        pairs = sorted(itertools.combinations(range(len(forest)), 2),
                       key=lambda p: clade_dist(forest[p[0]], forest[p[1]]))
        cands, best = [], None
        for rank, (i, j) in enumerate(pairs):
            d = clade_dist(forest[i], forest[j])
            if rank >= m:
                cands.append(dict(a=forest[i], b=forest[j], d=d, s=None))
                continue
            top = None
            for delta in LOOK_DELTAS:
                node, s = merge(forest[i], forest[j], max_age + delta)
                if top is None or s > top[0]:
                    top = (s, delta, node)
            cands.append(dict(a=forest[i], b=forest[j], d=d, s=top[0]))
            if best is None or top[0] > best[0]:
                best = top + (i, j)
        s, delta, node, i, j = best
        node.update(kind='imag', level=level + 2, s=s, delta=delta)
        steps.append(dict(node=node, s=s, delta=delta, cands=cands))
        forest = [f for k, f in enumerate(forest) if k not in (i, j)] + [node]
        max_age = node['age']
        psi += s
    return psi, steps


def run_particle(pair):
    leaves = {n: leaf(n) for n in SEQS}
    n1, dw = merge(leaves[pair[0]], leaves[pair[1]], AGE_1)
    n1.update(kind='real', level=1, name='N_1')
    forest = [leaves[n] for n in SEQS if n not in pair] + [n1]
    n_eff = min(LOOK_N, len(forest) - 1)
    psi, steps = rollout(forest, AGE_1, n_eff, M)
    return dict(pair=pair, dw=dw, psi=psi, steps=steps, n1=n1, final=steps[-1]['node'])


def check_pruning():
    """The increments along a full tree must sum to its log-likelihood."""
    lv = {n: leaf(n) for n in SEQS}
    a, s1 = merge(lv['L2'], lv['L4'], 0.1)
    b, s2 = merge(lv['L1'], lv['L3'], 0.15)
    r, s3 = merge(a, b, 0.4)
    direct = 0.0
    for site in range(N_SITES):
        obs = {n: NUC[SEQS[n][site]] for n in SEQS}
        like = 0.0
        for x, y, z in itertools.product(range(4), repeat=3):   # root, a, b states
            like += (0.25 * jc(0.3)[x, y] * jc(0.25)[x, z]
                     * jc(0.1)[y, obs['L2']] * jc(0.1)[y, obs['L4']]
                     * jc(0.15)[z, obs['L1']] * jc(0.15)[z, obs['L3']])
        direct += np.log(like)
    total = s1 + s2 + s3 + 4 * N_SITES * np.log(0.25)
    assert abs(total - direct) < 1e-9, (total, direct)


# ── drawing ───────────────────────────────────────────────────────────────────
LEAF_EDGE, LEAF_FILL = '#2d6a4f', '#d8f3dc'
NODE_EDGE, NODE_FILL = '#1a4d8f', '#dbeafe'
IMAG = '#555555'
SEP = '#4a90c4'
MUTED = '#555555'


def tex(name):
    return '$%s_{%s}$' % (name[0], name[-1])


def label(node):
    """Name of a root as it appears in the candidate list."""
    return tex(node['name']) if node['kind'] == 'leaf' else '$N_1$'


def leaf_order(node):
    if node['kids'] is None:
        return [node['name']]
    kids = sorted(node['kids'], key=lambda k: min(LEAF_RANK[n] for n in k['leaves']))
    return leaf_order(kids[0]) + leaf_order(kids[1])


def draw_tree(ax, part, x0, y0, dx, levels, r, fs, upto):
    """Draw the particle's forest with imagined merges up to level `upto`.

    Returns {level: (x, y)} for the internal nodes drawn.
    """
    order = leaf_order(part['final'])
    xs = {n: x0 + i * dx for i, n in enumerate(order)}
    pos = {}

    def place(node):
        if node['kids'] is None:
            return xs[node['name']], y0
        if node['level'] > upto:
            for k in node['kids']:
                place(k)
            return None
        pts = [place(k) for k in node['kids']]
        x, y = float(np.mean([p[0] for p in pts])), y0 + levels[node['level']]
        imag = node['kind'] == 'imag'
        for px, py in pts:
            ax.plot([px, x], [py, y], color=IMAG if imag else '#333333',
                    lw=0.9, ls=(0, (3, 2)) if imag else '-', zorder=1,
                    solid_capstyle='round')
        pos[node['level']] = (x, y)
        if imag:
            ax.add_patch(Circle((x, y), r * 0.85, fc='white', ec=IMAG, lw=0.9,
                                ls=(0, (2, 1.5)), zorder=3))
        else:
            ax.add_patch(Circle((x, y), r, fc=NODE_FILL, ec=NODE_EDGE, lw=0.9, zorder=3))
            ax.text(x, y, '$N_1$', ha='center', va='center', fontsize=fs,
                    color=NODE_EDGE, zorder=4)
        return x, y

    place(part['final'])
    for n, x in xs.items():
        ax.add_patch(Circle((x, y0), r, fc=LEAF_FILL, ec=LEAF_EDGE, lw=0.9, zorder=3))
        ax.text(x, y0, tex(n), ha='center', va='center', fontsize=fs,
                color=LEAF_EDGE, zorder=4)
    return pos


def style():
    plt.rcParams.update({'font.family': 'serif', 'font.serif': ['cmr10', 'DejaVu Serif'],
                         'mathtext.fontset': 'cm', 'axes.unicode_minus': False,
                         'axes.formatter.use_mathtext': True, 'pdf.fonttype': 42})


def canvas(W, H):
    """A figure whose data coordinates are inches."""
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis('off')
    return fig, ax


# top-row panels share one size so they line up as subfigures
PW, PH = 2.2, 2.05
Y0, DX, R, FS = 0.33, 0.44, 0.125, 7.5
LEVELS = {1: 0.40, 2: 0.66, 3: 1.06}
TREE_X = (PW - 3 * DX) / 2.0
TOP_Y = 1.93


def panel_a(A):
    """(a) the real merge of step 1 on particle A."""
    fig, ax = canvas(PW, PH)
    pos = draw_tree(ax, A, TREE_X, Y0, DX, LEVELS, R, FS, upto=1)
    ax.text(PW / 2, TOP_Y, r'$(L_2, L_4)$,  age $%.1f$' % AGE_1, ha='center',
            va='top', fontsize=8.5)
    ax.text(pos[1][0], pos[1][1] + 0.20, r'$\Delta w_1 = %.2f$' % A['dw'], ha='center',
            va='bottom', fontsize=8.5, color=NODE_EDGE)
    return fig


def panel_b(A):
    """(b) the first imagined merge and the candidate pairs it scored."""
    fig, ax = canvas(PW, PH)
    s1 = A['steps'][0]
    pos = draw_tree(ax, A, TREE_X, Y0, DX, LEVELS, R, FS, upto=2)
    ax.text(0.20, TOP_Y, 'pair', va='top', fontsize=7.5, color=MUTED)
    ax.text(0.95, TOP_Y, 'distance', va='top', ha='center', fontsize=7.5, color=MUTED)
    ax.text(1.62, TOP_Y, 'best score', va='top', ha='center', fontsize=7.5, color=MUTED)
    best_s = max(c['s'] for c in s1['cands'] if c['s'] is not None)
    for i, c in enumerate(s1['cands']):
        yy = TOP_Y - 0.17 * (i + 1)
        col = 'black' if c['s'] is not None else '#999999'
        ax.text(0.20, yy, '(%s, %s)' % (label(c['a']), label(c['b'])), va='top',
                fontsize=7.5, color=col)
        ax.text(0.95, yy, '$%.1f$' % c['d'], va='top', ha='center', fontsize=7.5, color=col)
        if c['s'] is None:
            txt = 'not scored'
        elif c['s'] == best_s:
            txt = r'$\mathbf{%.2f}$' % c['s']
        else:
            txt = '$%.2f$' % c['s']
        ax.text(1.62, yy, txt, va='top', ha='center', fontsize=7.5, color=col)
        if c['s'] == best_s:
            ax.text(1.93, yy, 'best', va='top', fontsize=7.5, style='italic')
    ax.text(pos[2][0] - 0.16, pos[2][1] + 0.03, r'$s_1 = %.2f$' % s1['s'], ha='right',
            va='center', fontsize=8.5, color=IMAG)
    return fig


def panel_c(A):
    """(c) the second imagined merge and psi."""
    fig, ax = canvas(PW, PH)
    s2 = A['steps'][1]
    pos = draw_tree(ax, A, TREE_X, Y0, DX, LEVELS, R, FS, upto=3)
    ax.text(pos[2][0] - 0.16, pos[2][1] + 0.03, r'$s_1$', ha='right', va='center',
            fontsize=8.5, color=IMAG)
    ax.text(pos[3][0] + 0.17, pos[3][1] + 0.02, r'$s_2 = %.2f$' % s2['s'], ha='left',
            va='center', fontsize=8.5, color=IMAG)
    ax.text(PW / 2, TOP_Y, r'$\psi_1 = s_1 + s_2 = %.2f$' % A['psi'], ha='center',
            va='top', fontsize=9.5)
    return fig


def panel_d(parts):
    """(d) three particles after step 1, each with its rollout."""
    cw = 1.42
    W, H = 3 * cw + 0.24, 1.90
    fig, ax = canvas(W, H)
    y0b, dxb, rb, fsb = 0.68, 0.30, 0.10, 6.0
    levels_b = {1: 0.30, 2: 0.52, 3: 0.82}
    for k, (name, part) in enumerate(zip('ABC', parts)):
        cx = 0.12 + k * cw
        draw_tree(ax, part, cx + (cw - 3 * dxb) / 2.0, y0b, dxb, levels_b, rb, fsb, upto=3)
        ax.text(cx + cw / 2, 1.76, 'particle %s' % name, ha='center', va='center',
                fontsize=8.5)
        rows = [(r'$\Delta w_1$', part['dw']), (r'$\psi_1$', part['psi']),
                (r'$\Delta w_1 + \psi_1$', part['dw'] + part['psi'])]
        for i, (lab, val) in enumerate(rows):
            yy = 0.42 - 0.15 * i
            ax.text(cx + cw / 2 + 0.12, yy, lab, ha='right', va='center', fontsize=7.5)
            ax.text(cx + cw / 2 + 0.20, yy,
                    (r'$\mathbf{%.2f}$' if i == 2 else '$%.2f$') % val,
                    ha='left', va='center', fontsize=7.5)
    return fig


def shares(parts):
    dw = np.array([p['dw'] for p in parts])
    ell = np.array([p['dw'] + p['psi'] for p in parts])
    plain = np.exp(dw - dw.max())
    look = np.exp(ell - ell.max())
    return plain / plain.sum(), look / look.sum()


def panel_e(parts):
    """(e) share of the resampled population, with and without psi."""
    plain, look = shares(parts)
    W, H = 2.0, 1.90
    fig = plt.figure(figsize=(W, H))
    bx = fig.add_axes([0.40 / W, 0.30 / H, 1.52 / W, 1.14 / H])
    x = np.arange(len(parts))
    bw = 0.36
    b1 = bx.bar(x - bw / 2 - 0.02, plain, bw, fc='white', ec='#333333', lw=0.8,
                hatch='////', label=r'plain: $\Delta w_1$')
    b2 = bx.bar(x + bw / 2 + 0.02, look, bw, fc=NODE_EDGE, ec=NODE_EDGE, lw=0.8,
                label=r'lookahead: $\Delta w_1 + \psi_1$')
    for bars in (b1, b2):
        for b in bars:
            h = b.get_height()
            bx.text(b.get_x() + b.get_width() / 2, h + 0.02, '%.2f' % h, ha='center',
                    va='bottom', fontsize=6.5)
    bx.set_xticks(x)
    bx.set_xticklabels(list('ABC'), fontsize=8)
    bx.set_ylim(0, 1.0)
    bx.set_yticks([0, 0.5, 1.0])
    bx.tick_params(axis='y', labelsize=7, length=2.5)
    bx.tick_params(axis='x', length=0)
    bx.set_ylabel('share after resampling', fontsize=7.5)
    for side in ('top', 'right'):
        bx.spines[side].set_visible(False)
    bx.legend(loc='lower center', bbox_to_anchor=(0.45, 1.06), fontsize=7, frameon=False,
              handlelength=1.4, borderaxespad=0, labelspacing=0.25)
    return fig


PANELS = [('a', panel_a, 'A'), ('b', panel_b, 'A'), ('c', panel_c, 'A'),
          ('d', panel_d, 'all'), ('e', panel_e, 'all')]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--paper-dir', default=None,
                    help='also copy the PDF to this directory (the paper figures folder)')
    args = ap.parse_args()

    check_pruning()
    parts = [run_particle(pair) for _name, pair in PARTICLES]
    plain, look = shares(parts)

    print('particle  pair        dw      psi   dw+psi   plain    look')
    for (name, pair), p, a, b in zip(PARTICLES, parts, plain, look):
        print('%-8s  (%s,%s)  %6.2f  %6.2f  %7.2f  %6.3f  %6.3f'
              % (name, pair[0], pair[1], p['dw'], p['psi'], p['dw'] + p['psi'], a, b))
    for name, p in zip('ABC', parts):
        for k, st in enumerate(p['steps'], 1):
            print('  %s imagined merge %d: s = %.2f at delta = %.2f; candidates %s'
                  % (name, k, st['s'], st['delta'],
                     [(c['a']['leaves'], c['b']['leaves'], c['d'],
                       None if c['s'] is None else round(c['s'], 2)) for c in st['cands']]))

    style()
    os.makedirs(FIG_DIR, exist_ok=True)
    if args.paper_dir:
        os.makedirs(args.paper_dir, exist_ok=True)
    for key, fn, arg in PANELS:
        fig = fn(parts[0] if arg == 'A' else parts)
        pdf = os.path.join(FIG_DIR, 'rollout_lookahead_%s.pdf' % key)
        fig.savefig(pdf)
        fig.savefig(pdf[:-4] + '.png', dpi=200)
        plt.close(fig)
        print('wrote', pdf)
        if args.paper_dir:
            print('wrote', shutil.copy(pdf, args.paper_dir))


if __name__ == '__main__':
    main()
