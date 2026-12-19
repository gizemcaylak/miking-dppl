#!/usr/bin/env python3
"""Challenge figures on primates, from results/challenge/primates_trace.npz
(written by run_challenge.py).

  primates_ess_challenge.pdf      ESS (% of N) per merge event, plain SMC vs the
                                  merge order fixed to the MAP history. Dots are
                                  means over runs, whiskers min-max.
  myopic_primates_free_post.pdf   mean log weight of the particles that survive
                                  resampling, per event, for the same two arms;
                                  boxes are mean +- 1 SD. Shaded events are those
                                  where the MAP history and plain SMC's typical
                                  history merge different clades; brackets give
                                  the difference once the two have diverged.

Run from coreppl/models/tree-inference/smc/:  python3 challenge/make_challenge_figures.py
"""
import os

import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.lines as mlines          # noqa: E402
import matplotlib.pyplot as plt            # noqa: E402
from matplotlib.patches import Patch, Rectangle   # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
SMC = os.path.dirname(HERE)
TRACE = os.path.join(SMC, 'results', 'challenge', 'primates_trace.npz')
OUT_DIR = os.path.join(SMC, 'figures')

C_FREE, C_MAP, C_REF = '#009E73', '#0072B2', '#888888'

# Clades formed at each event (leaf numbering as in run_challenge.py): the MAP
# history and the history plain SMC settles on.
ALL = set(range(12))
MAP_CLADES = [{7, 8}, {2, 3}, {7, 8, 9}, {2, 3, 4}, {7, 8, 9, 10}, {2, 3, 4, 5},
              {2, 3, 4, 5, 6}, {0, 1}, {2, 3, 4, 5, 6, 7, 8, 9, 10},
              {2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, ALL]
SMC_CLADES = [{7, 8}, {7, 8, 9}, {2, 3}, {2, 3, 4}, {7, 8, 9, 10}, {2, 3, 4, 5},
              {2, 3, 4, 5, 6}, {2, 3, 4, 5, 6, 7, 8, 9, 10},
              {2, 3, 4, 5, 6, 7, 8, 9, 10, 11}, ALL - {0}, ALL]


# The two orders swap events 2 and 3 (same clades, so the weights cancel) and
# genuinely part from event 8 on; brackets are drawn from there.
DIVERGED = 7


def style(ax):
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)
    ax.tick_params(colors='#222222')
    ax.grid(axis='y', alpha=0.15, ls='--')
    ax.set_axisbelow(True)


def save(fig, name):
    os.makedirs(OUT_DIR, exist_ok=True)
    fig.savefig(os.path.join(OUT_DIR, name + '.pdf'), bbox_inches='tight')
    fig.savefig(os.path.join(OUT_DIR, name + '.png'), dpi=220, bbox_inches='tight')
    plt.close(fig)
    print('saved %s' % os.path.join(OUT_DIR, name + '.pdf'))


def ess_figure(d):
    n = int(d['particles'])
    arms = [(100 * d['free_ess'] / n, C_FREE, 'o', 'uniform merge proposal'),
            (100 * d['map_ess'] / n, C_MAP, 's', 'forced MAP history')]
    ev = np.arange(1, arms[0][0].shape[1] + 1)
    fig, ax = plt.subplots(figsize=(6.0, 3.4))
    ax.axhline(100, color=C_REF, ls='--', lw=0.9)
    ax.text(0.55, 100, 'ESS = N', ha='left', va='bottom', fontsize=7.5, color=C_REF)
    for (pct, col, mk, _), off in zip(arms, (-0.13, 0.13)):
        for x, lo, hi in zip(ev + off, pct.min(axis=0), pct.max(axis=0)):
            ax.plot([x, x], [lo, hi], color=col, lw=1.1, alpha=0.75)
        ax.plot(ev + off, pct.mean(axis=0), mk, color=col, ms=5.5, mec='white', mew=0.8)
    mu = arms[0][0].mean(axis=0)
    w = int(np.argmin(mu))
    ax.annotate('%.2f%% of %s particles' % (mu[w], format(n, ',')),
                xy=(ev[w] - 0.13, mu[w]), xytext=(-10, -30), textcoords='offset points',
                ha='right', va='top', fontsize=8, color=C_FREE, fontweight='bold',
                arrowprops=dict(arrowstyle='-', color=C_FREE, lw=0.8))
    ax.set_yscale('log')
    ax.set_ylim(0.008, 260)
    ax.set_yticks([0.01, 0.1, 1, 10, 100])
    ax.set_yticklabels(['0.01%', '0.1%', '1%', '10%', '100%'])
    ax.set_xticks(ev)
    ax.set_xlim(0.4, len(ev) + 0.6)
    ax.set_xlabel('coalescent event')
    ax.set_ylabel('ESS (% of N)')
    ax.legend(handles=[mlines.Line2D([], [], color=c, marker=mk, ls='none', ms=5.5, label=l)
                       for _, c, mk, l in arms],
              loc='lower left', fontsize=8, framealpha=0.9, edgecolor='#cccccc')
    style(ax)
    fig.tight_layout()
    save(fig, 'primates_ess_challenge')


def survivors_figure(d):
    n, runs = int(d['particles']), d['map_post'].shape[0]
    arms = [(d['map_post'], C_MAP, -0.14), (d['free_post'], C_FREE, 0.14)]
    ev = np.arange(1, d['map_post'].shape[1] + 1)
    fig, ax = plt.subplots(figsize=(6.5, 4.2))
    for i in range(len(ev)):
        if MAP_CLADES[i] != SMC_CLADES[i]:
            ax.axvspan(ev[i] - 0.5, ev[i] + 0.5, color='#bbbbbb', alpha=0.22, lw=0, zorder=0)
    for vals, col, off in arms:
        mu, sd = vals.mean(axis=0), vals.std(axis=0, ddof=1)
        for x, col_vals in zip(ev + off, vals.T):
            for v in col_vals:
                ax.plot([x - 0.125, x + 0.125], [v, v], color=col, lw=0.8, alpha=0.35, zorder=2)
        for x, m, s in zip(ev + off, mu, sd):
            ax.add_patch(Rectangle((x - 0.09, m - s), 0.18, 2 * s, facecolor=col, alpha=0.28,
                                   edgecolor=col, lw=0.9, zorder=3))
        ax.plot(ev + off, mu, 'o', color=col, ms=4, zorder=5)
    mu_map, mu_free = d['map_post'].mean(axis=0), d['free_post'].mean(axis=0)
    for i in range(DIVERGED, len(ev)):
        lo, hi = sorted((mu_map[i], mu_free[i]))
        col = C_MAP if mu_map[i] > mu_free[i] else C_FREE
        bx = ev[i] + 0.26
        for y in (lo, hi):
            ax.plot([bx - 0.06, bx + 0.06], [y, y], color='#333333', lw=0.9, zorder=6)
        ax.plot([bx, bx], [lo, hi], color='#333333', lw=0.9, zorder=6)
        delta = mu_free[i] - mu_map[i]
        ax.text(bx + 0.09, (lo + hi) / 2, '%+.0f' % delta, ha='left', va='center',
                fontsize=6.8, color=col, fontweight='bold', zorder=7,
                bbox=dict(boxstyle='round,pad=0.18', fc='white', ec=col, lw=0.5, alpha=0.92))
    ax.set_xticks(ev)
    ax.set_xlim(0.3, len(ev) + 0.7)
    ax.set_xlabel('coalescent event')
    ax.set_ylabel('Mean log-weight of surviving particles')
    ax.legend(handles=[
        mlines.Line2D([], [], color=C_MAP, marker='o', ls='none', ms=6,
                      label='Constrained to T1.h1 (MrBayes)'),
        mlines.Line2D([], [], color=C_FREE, marker='o', ls='none', ms=6,
                      label='Unconstrained SMC'),
        Patch(facecolor='#bbbbbb', alpha=0.22, label='different merge')],
        loc='lower left', fontsize=8, framealpha=0.9, edgecolor='#cccccc',
        title='N = %s particles, %d runs  (mean \u00b1 1 SD)\nafter resampling'
              % (format(n, ','), runs), title_fontsize=7)
    style(ax)
    fig.tight_layout()
    save(fig, 'myopic_primates_free_post')


def main():
    plt.rcParams.update({'font.family': 'serif', 'font.size': 10, 'axes.labelsize': 10,
                         'xtick.labelsize': 9, 'ytick.labelsize': 9})
    d = np.load(TRACE)
    ess_figure(d)
    survivors_figure(d)


if __name__ == '__main__':
    main()
