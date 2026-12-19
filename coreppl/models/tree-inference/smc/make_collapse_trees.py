#!/usr/bin/env python3
"""Collapsed chronograms of the MrBayes MAP history and the history plain SMC collapses to
(Challenge 2 figure).

Both histories share the topology of the Macaca clade (4 taxa) and the Hominoidea clade
(5 taxa); only the merge order inside them differs, and in both histories these two
clades use up merges 1-7. They are drawn as triangles so that only the part where the
histories differ is visible: how Tarsius, Lemur and Saimiri join (merges 8-11).

  MAP history (T1.h1)  ages = mean over MrBayes post-burn-in trees with this history
                       (mrbayes/primates_mcmc.nex.run{1,2}.t)
  SMC history (C1.h1)  ages = mean over plain-SMC particles with this history
                       (results/primates/primates/coalescent-original/N30000/seed*)
Histories are ranked by node age via history_utils, never by the order in the sp file.

Output: figures/tree_{t1_h1,greedy}_collapsed.{pdf,png}

Usage, from the repository root:  python3 coreppl/models/tree-inference/smc/make_collapse_trees.py
"""
import ast
import glob
import os
import re
import sys
from collections import defaultdict

import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt   # noqa: E402

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
from history_utils import (rebuild_tree, node_ages, parse_tl_file,   # noqa: E402
                           parse_newick, clades_heights)

OUT_DIR = os.path.join(SCRIPT_DIR, 'figures')
MB_T = [os.path.join(SCRIPT_DIR, 'mrbayes', 'primates_mcmc.nex.run%d.t' % i) for i in (1, 2)]
MB_BURNIN_GEN = 2_500_000                     # 25% of ngen = 10,000,000
SMC_DIRS = sorted(glob.glob(os.path.join(
    SCRIPT_DIR, 'results', 'primates', 'primates', 'coalescent-original',
    'N30000', 'seed*')))

_OG_COLOR = '#C94B20'      # Tarsius & Lemur, the discriminating pair
_TREE_COLOR = '#222222'
_RANK_COLOR = '#333333'
_TRI_FILL = '#e6e6e6'

SPECIES = {0: 'Tarsius', 1: 'Lemur', 2: 'Homo', 3: 'Pan', 4: 'Gorilla', 5: 'Pongo',
           6: 'Hylobates', 7: 'M_fuscata', 8: 'M_mulatta', 9: 'M_fascicularis',
           10: 'M_sylvanus', 11: 'Saimiri'}
LABEL = {'Tarsius': 'Tarsius syrichta', 'Lemur': 'Lemur catta', 'Saimiri': 'Saimiri sciureus'}
LEAF_ORDER = [0, 1, 7, 8, 9, 10, 2, 3, 4, 5, 6, 11]
_leaf_rank = {sp: i for i, sp in enumerate(LEAF_ORDER)}

MACACA = frozenset({7, 8, 9, 10})
HOMINOIDEA = frozenset({2, 3, 4, 5, 6})
COLLAPSE = {MACACA: 'Macaca', HOMINOIDEA: 'Hominoidea'}


# ── the two histories, as ordered clades (youngest merge first) ───────────────
def _hist(*merges):
    return tuple(frozenset(m) for m in merges)


_SHARED_MB = [(7, 8), (2, 3), (7, 8, 9), (2, 3, 4), (7, 8, 9, 10), (2, 3, 4, 5),
              (2, 3, 4, 5, 6)]
_SHARED_GR = [(7, 8), (7, 8, 9), (2, 3), (2, 3, 4), (7, 8, 9, 10), (2, 3, 4, 5),
              (2, 3, 4, 5, 6)]
_APES_OWM = (2, 3, 4, 5, 6, 7, 8, 9, 10)
_BIG = (2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
_ALL = tuple(range(12))
MAP_HISTORY = _hist(*_SHARED_MB, (0, 1), _APES_OWM, _BIG, _ALL)
SMC_HISTORY = _hist(*_SHARED_GR, _APES_OWM, _BIG, (1,) + _BIG, _ALL)


# ── mean node ages of one history ─────────────────────────────────────────────
def mb_mean_ages(target):
    acc, n = defaultdict(list), 0
    for path in MB_T:
        for line in open(path):
            m = re.match(r'\s*tree gen\.(\d+)\s*=\s*(?:\[&[^\]]*\]\s*)?(\(.*)', line)
            if not m or int(m.group(1)) < MB_BURNIN_GEN:
                continue
            ch = clades_heights(parse_newick(m.group(2)))
            if tuple(c for c, _h in sorted(ch, key=lambda x: x[1])) != target:
                continue
            for c, h in ch:
                acc[c].append(h)
            n += 1
    return {c: float(np.mean(v)) for c, v in acc.items()}, n


def smc_mean_ages(target):
    acc, n, total = defaultdict(list), 0, 0
    for d in SMC_DIRS:
        splits = [ast.literal_eval(re.match(r'\s*(\[.*\])\s+', ln).group(1))
                  for ln in open(os.path.join(d, 'sp.txt')) if re.match(r'\s*\[', ln)]
        bls = parse_tl_file(os.path.join(d, 'tl.txt'))
        for s, b in zip(splits, bls):
            total += 1
            ages = node_ages(rebuild_tree(s), b)
            if tuple(c for c, _a in sorted(ages.items(), key=lambda kv: kv[1])) != target:
                continue
            for c, a in ages.items():
                acc[c].append(a)
            n += 1
    return {c: float(np.mean(v)) for c, v in acc.items()}, n, total


# ── drawing ───────────────────────────────────────────────────────────────────
def build_nested(ages):
    clades = sorted(ages, key=len)

    def children(c):
        subs = [d for d in clades if d < c]
        maximal = [d for d in subs if not any(d < e < c for e in subs)]
        covered = frozenset().union(*maximal) if maximal else frozenset()
        parts = list(maximal) + [frozenset({i}) for i in sorted(c - covered)]
        assert len(parts) == 2, sorted(c)
        parts.sort(key=lambda p: min(_leaf_rank[t] for t in p))
        return parts

    def build(c):
        if len(c) == 1:
            return ('leaf', next(iter(c)))
        l, r = children(c)
        return ('node', build(l), build(r), c)

    return build(clades[-1])


def render(ax, ages, sisters, lw=1.6, fontsize=8.5, rank_fontsize=8.0):
    tree = build_nested(ages)
    root_age = ages[tree[3]]
    rank = {c: i for i, c in enumerate(sorted(ages, key=lambda c: ages[c]), start=1)}
    row, leaf_pos, node_pos = [0], {}, {}

    def xpos(age):
        return 1.0 - age / root_age

    def label(x, y, text, col, **kw):
        ax.text(x + 0.018, y, text, va='center', ha='left', fontsize=fontsize, color=col,
                zorder=4, **kw)

    def rec(t, par_x):
        if t[0] == 'leaf':
            y = float(row[0])
            row[0] += 1
            leaf_pos[t[1]] = y
            col = _OG_COLOR if t[1] in (0, 1) else _TREE_COLOR
            ax.plot([par_x, 1.0], [y, y], color=col, lw=lw, solid_capstyle='butt', zorder=3)
            name = SPECIES[t[1]]
            label(1.0, y, LABEL.get(name, name), col if t[1] in (0, 1) else 'black',
                  style='italic')
            return y
        node_x = xpos(ages[t[3]])
        if t[3] in COLLAPSE:                     # shared-topology clade -> triangle
            y = float(row[0])
            row[0] += 1
            ax.plot([par_x, node_x], [y, y], color=_TREE_COLOR, lw=lw,
                    solid_capstyle='butt', zorder=3)
            ax.add_patch(plt.Polygon([(node_x, y), (1.0, y - 0.36), (1.0, y + 0.36)],
                                     closed=True, fc=_TRI_FILL, ec=_TREE_COLOR, lw=lw * 0.6,
                                     zorder=2))
            name = COLLAPSE[t[3]]
            name = r'$\mathit{%s}$' % name if name == 'Macaca' else name   # genus in italics
            ax.text(1.018, y, '%s (%d taxa)' % (name, len(t[3])), va='center', ha='left',
                    fontsize=fontsize, zorder=4)
            node_pos[t[3]] = (node_x, y)
            return y
        ys = [rec(t[1], node_x), rec(t[2], node_x)]
        my_y = (min(ys) + max(ys)) / 2
        node_pos[t[3]] = (node_x, my_y)
        ax.plot([node_x, node_x], [min(ys), max(ys)], color=_TREE_COLOR, lw=lw,
                solid_capstyle='butt', zorder=3)
        if par_x is not None:
            ax.plot([par_x, node_x], [my_y, my_y], color=_TREE_COLOR, lw=lw,
                    solid_capstyle='butt', zorder=3)
        return my_y

    rec(tree, None)
    n = row[0]

    for c, (x, y) in node_pos.items():
        ax.annotate(str(rank[c]), xy=(x, y), xytext=(-2, -4), textcoords='offset points',
                    ha='right', va='bottom', zorder=6, fontweight='bold',
                    fontsize=rank_fontsize, color=_RANK_COLOR,
                    bbox=dict(boxstyle='round,pad=0.16', fc='white', ec=_RANK_COLOR,
                              lw=0.5, alpha=0.92))

    y_lo, y_hi = sorted((leaf_pos[0], leaf_pos[1]))
    if sisters:
        ax.axhspan(y_lo - 0.45, y_hi + 0.45, facecolor=_OG_COLOR, alpha=0.07, zorder=1)
        ax.annotate('', xy=(1.40, y_lo), xytext=(1.40, y_hi),
                    arrowprops=dict(arrowstyle='|-|', color=_OG_COLOR, lw=1.4,
                                    mutation_scale=5))
        txt = 'sisters'
    else:
        ax.annotate('', xy=(1.40, y_lo), xytext=(1.40, y_hi),
                    arrowprops=dict(arrowstyle='-', color=_OG_COLOR, lw=1.2,
                                    linestyle='dashed'))
        txt = 'not\nsisters'
    ax.text(1.43, (y_lo + y_hi) / 2, txt, va='center', ha='left', fontsize=7.5,
            color=_OG_COLOR, style='italic')

    ax.set_xlim(-0.06, 1.6)
    ax.set_ylim(n - 0.5, -0.5)
    ax.axis('off')
    return sorted(rank[c] for c in node_pos)


def save(fig, name):
    os.makedirs(OUT_DIR, exist_ok=True)
    for ext in ('pdf', 'png'):
        fig.savefig(os.path.join(OUT_DIR, name + '.' + ext), dpi=220, bbox_inches='tight')
    plt.close(fig)
    print('saved', os.path.join(OUT_DIR, name + '.pdf'))


def main():
    plt.rcParams.update({'font.family': 'sans-serif', 'mathtext.fontset': 'dejavusans'})
    ages, n = mb_mean_ages(MAP_HISTORY)
    print('MAP history: mean over %d MrBayes trees' % n)
    assert n > 0
    fig, ax = plt.subplots(figsize=(5.4, 2.3))
    print('  visible ranks:', render(ax, ages, sisters=True))
    save(fig, 'tree_t1_h1_collapsed')

    ages, n, total = smc_mean_ages(SMC_HISTORY)
    print('SMC history: mean over %d of %d particles (%d runs)' % (n, total, len(SMC_DIRS)))
    assert n > 0
    fig, ax = plt.subplots(figsize=(5.4, 2.3))
    print('  visible ranks:', render(ax, ages, sisters=False))
    save(fig, 'tree_greedy_collapsed')


if __name__ == '__main__':
    main()
