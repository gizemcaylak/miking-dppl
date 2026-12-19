#!/usr/bin/env python3
"""Plain-SMC log Z against the number of particles N on primates (30 runs per N,
from results/primates), with the MrBayes stepping-stone reference
(results/mrbayes-ss/primates/ss/ngen1000000).

Output: figures/primates_logz_vs_n.{pdf,png}

Usage, from the repository root:  python3 coreppl/models/tree-inference/smc/make_logz_vs_n.py
"""
import glob
import json
import os

import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt   # noqa: E402

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
RESULTS = os.path.join(SCRIPT_DIR, 'results')
OUT_DIR = os.path.join(SCRIPT_DIR, 'figures')
EXPERIMENTS = {n: 'primates' for n in (1000, 3000, 10000, 30000)}
MODEL = 'coalescent-original'
SS_DIR = os.path.join(RESULTS, 'mrbayes-ss', 'primates', 'ss', 'ngen1000000')

C_SMC = '#009E73'         # plain SMC, as in Challenge 1
C_REF = '#888888'


def ok_logz(pattern):
    out = []
    for f in sorted(glob.glob(pattern)):
        m = json.load(open(f))
        if m.get('status') == 'ok' and m.get('logz') is not None:
            out.append(m['logz'])
    return np.array(out)


def main():
    data = {n: ok_logz(os.path.join(RESULTS, e, 'primates', MODEL, 'N%d' % n, 'seed*',
                                    'meta.json'))
            for n, e in EXPERIMENTS.items()}
    ref = ok_logz(os.path.join(SS_DIR, '*', 'meta.json')).mean()
    print('MrBayes reference log Z: %.2f' % ref)
    for n, v in data.items():
        print('N=%7d: runs %d, mean %.1f, sd %.2f, gap %+.1f'
              % (n, len(v), v.mean(), v.std(ddof=1), v.mean() - ref))

    plt.rcParams.update({'font.family': 'serif', 'font.size': 10, 'axes.labelsize': 10,
                         'xtick.labelsize': 9, 'ytick.labelsize': 9})
    fig, ax = plt.subplots(figsize=(6.0, 3.2))
    ax.axhline(ref, color=C_REF, ls='--', lw=1.0, zorder=1)
    ax.text(0.02, ref, ('MrBayes (%.1f)' % ref).replace('-', '−'),
            transform=ax.get_yaxis_transform(), ha='left', va='bottom', fontsize=8,
            color='#555555')

    rng = np.random.default_rng(0)
    ns = list(data)
    for i, n in enumerate(ns):
        v = data[n]
        x = i + rng.uniform(-0.12, 0.12, len(v))
        ax.plot(x, v, 'o', color=C_SMC, ms=4, alpha=0.6, mec='none', zorder=3)
        ax.plot([i - 0.25, i + 0.25], [v.mean()] * 2, color='#222222', lw=1.6, zorder=4)

    # small N spreads over hundreds of nats: clip the axis so the gap stays visible and
    # mark the runs that fall below it
    ylo = max(ref - 75, 10 * np.floor((min(v.min() for v in data.values()) - 3) / 10))
    for i, n in enumerate(ns):
        k = int((data[n] < ylo).sum())
        if k:
            ax.annotate(('%d run%s below\n(mean %.0f)' % (k, 's' if k > 1 else '',
                                                         data[n].mean())).replace('-', '−'),
                        xy=(i, ylo), xytext=(22, 8), textcoords='offset points',
                        ha='left', va='bottom', fontsize=7.5, color='#555555',
                        arrowprops=dict(arrowstyle='-|>', color='#555555', lw=0.8,
                                        shrinkA=0, shrinkB=0))
    ax.set_ylim(ylo, ref + 10)
    ax.set_xticks(range(len(ns)))
    ax.set_xticklabels(['{:,}'.format(n) for n in ns])
    ax.set_xlabel('number of particles N', labelpad=3)
    ax.set_ylabel('log Z estimate')
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)
    ax.tick_params(colors='#222222')
    ax.grid(axis='y', alpha=0.15, ls='--')
    ax.set_axisbelow(True)

    fig.tight_layout()
    os.makedirs(OUT_DIR, exist_ok=True)
    for ext in ('pdf', 'png'):
        fig.savefig(os.path.join(OUT_DIR, 'primates_logz_vs_n.' + ext), dpi=220,
                    bbox_inches='tight')
    print('saved', os.path.join(OUT_DIR, 'primates_logz_vs_n.pdf'))


if __name__ == '__main__':
    main()
