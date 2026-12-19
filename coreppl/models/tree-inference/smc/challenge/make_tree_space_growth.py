#!/usr/bin/env python3
"""Growth-curve figure for the "Tree space" challenge (Section 3).

Visualizes the combinatorial explosion of tree space vs. the number of taxa, so the
reader sees *why* the space is hard -- not just that the naive proposal returns a wrong
answer. Three exact counts on a log y-axis:

  * ranked histories   n!(n-1)!/2^(n-1)   -- emphasized: the space the clock-coalescent
                                             SMC actually walks (topology + coalescent
                                             order). This equals the product, over the
                                             n-1 coalescent steps, of the C(k,2) merge
                                             choices the uniform proposal faces:
                                                 prod_{k=2..n} C(k,2) = n!(n-1)!/2^(n-1).
  * rooted topologies  (2n-3)!!
  * unrooted topologies (2n-5)!!

The primates dataset (n = 12) is marked, and a 10^80 reference line ("atoms in the
observable universe") shows the history space overtakes it within ~40 taxa.

Draws only -- runs no model. Output matches the other section-3 figures (white bg, both
.pdf and .png at 220 dpi, bbox_inches='tight'), written to figures/ (the paper-figure
directory; diagnostic figures live in the *_results/ directories).
"""
import os
from math import factorial

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_DIR    = os.path.join(SCRIPT_DIR, '..', 'figures')

# Colorblind-safe palette, consistent with the rest of the section-3 figures.
C_HIST     = '#0072B2'   # ranked histories  (emphasized)
C_ROOTED   = '#009E73'   # rooted topologies
C_UNROOTED = '#E69F00'   # unrooted topologies
C_REF      = '#8A8A8A'   # grey reference lines

N_MIN, N_MAX = 4, 40
PRIMATES_N   = 12
ATOMS_UNIVERSE = 1e80    # ~ number of atoms in the observable universe


def double_factorial(m):
    """m!! = m*(m-2)*(m-4)*... down to 1 (or 2). Exact int; 0!!=(-1)!!=1."""
    if m <= 0:
        return 1
    r = 1
    while m > 1:
        r *= m
        m -= 2
    return r


def ranked_histories(n):
    """Number of ranked (labeled) histories on n taxa: n!(n-1)!/2^(n-1).

    = prod_{k=2..n} C(k,2): at a step with k clades left the uniform proposal picks 1 of
    C(k,2) merges, and these choices multiply across the n-1 coalescent steps.
    """
    return factorial(n) * factorial(n - 1) // (2 ** (n - 1))


def rooted_topos(n):
    """Number of rooted binary tree topologies on n leaves: (2n-3)!!."""
    return double_factorial(2 * n - 3)


def unrooted_topos(n):
    """Number of unrooted binary tree topologies on n leaves: (2n-5)!!."""
    return double_factorial(2 * n - 5)


def _sci(v):
    """Format a big integer as a compact 'a x 10^b' string for annotations."""
    s = f'{v:.2e}'                       # e.g. '9.34e+12'
    mant, exp = s.split('e')
    return rf'{mant}\times10^{{{int(exp)}}}'


def main():
    ns = list(range(N_MIN, N_MAX + 1))
    hist     = [ranked_histories(n) for n in ns]
    rooted   = [rooted_topos(n)     for n in ns]
    unrooted = [unrooted_topos(n)   for n in ns]

    # Console verification (numbers behind the caption).
    hp = ranked_histories(PRIMATES_N)
    rp = rooted_topos(PRIMATES_N)
    up = unrooted_topos(PRIMATES_N)
    print(f'primates n={PRIMATES_N}:')
    print(f'  ranked histories   = {hp:,}  (~{hp:.3e})')
    print(f'  rooted topologies  = {rp:,}  (~{rp:.3e})')
    print(f'  unrooted topologies= {up:,}  (~{up:.3e})')
    cross = next((n for n in ns if ranked_histories(n) > ATOMS_UNIVERSE), None)
    print(f'  ranked histories exceed 10^80 at n = {cross}')

    plt.rcParams.update({'font.size': 11})
    fig, ax = plt.subplots(figsize=(6.0, 4.2))
    fig.patch.set_facecolor('white')

    ax.set_yscale('log')

    # Reference lines first (drawn under the curves).
    ax.axhline(ATOMS_UNIVERSE, color=C_REF, ls=':', lw=1.2, zorder=1)
    ax.text(N_MIN + 0.2, ATOMS_UNIVERSE * 2.2,
            'atoms in the observable universe', color=C_REF, fontsize=8.5,
            va='bottom', ha='left')
    ax.axvline(PRIMATES_N, color=C_REF, ls='--', lw=1.1, zorder=1)

    # Curves: reference topologies thin, ranked histories emphasized and on top.
    # Legend labels stay plain-language; the count formulas live in the caption.
    ax.plot(ns, unrooted, color=C_UNROOTED, lw=1.8, marker='',
            label='unrooted topologies (shape only)', zorder=2)
    ax.plot(ns, rooted, color=C_ROOTED, lw=1.8, marker='',
            label='rooted topologies (shape + ancestor)', zorder=3)
    ax.plot(ns, hist, color=C_HIST, lw=3.0, marker='',
            label='ranked histories (what SMC walks)', zorder=4)

    # Primates marker + value callout on the (emphasized) history curve. Placed up-left
    # of the marker, in the empty region, so it clears the lower-right legend.
    ax.plot([PRIMATES_N], [hp], 'o', color=C_HIST, ms=7,
            markeredgecolor='white', markeredgewidth=1.0, zorder=5)
    ax.annotate(rf'primates ($n=12$):' + '\n' + rf'${_sci(hp)}$ histories',
                xy=(PRIMATES_N, hp), xytext=(4.6, 4e18),
                fontsize=9.0, color=C_HIST, va='center', ha='left',
                arrowprops=dict(arrowstyle='-', color=C_HIST, lw=1.0))

    ax.set_xlabel('number of taxa $n$', fontsize=11)
    # 'trees / histories': the three curves count different objects on one axis -- a
    # ranked history is a tree PLUS a coalescence order, so 'trees' alone is inaccurate.
    ax.set_ylabel('number of distinct trees / histories', fontsize=11)
    # No in-figure title: the paper's \caption carries it (see figure_captions.csv).
    ax.set_xlim(N_MIN, N_MAX)
    ax.set_ylim(1, 1e100)
    ax.tick_params(labelsize=9)
    # Upper left, anchored below the 'atoms' reference label: the only region all three
    # curves stay clear of (lower right would sit on top of them).
    ax.legend(loc='upper left', bbox_to_anchor=(0.02, 0.79), fontsize=7.5,
              handlelength=1.4, labelspacing=0.35, borderpad=0.4,
              framealpha=1.0, edgecolor='#cccccc')
    ax.grid(True, which='major', axis='y', ls=':', lw=0.5, color='#DDDDDD', zorder=0)

    os.makedirs(OUT_DIR, exist_ok=True)
    for ext in ('pdf', 'png'):
        fig.savefig(os.path.join(OUT_DIR, f'tree_space_growth.{ext}'),
                    dpi=220, bbox_inches='tight')
    print(f'\nSaved tree_space_growth.pdf / .png to {OUT_DIR}')


if __name__ == '__main__':
    main()
