#!/usr/bin/env python3
"""Results-section figures and tables for the primates dataset.

Reads finished runs only (experiments/run_primates.sh writes them):

  results/primates          the four CorePPL samplers, N = 300 ... 30,000, 30 runs each
  results/primates-timing   the same, 2 runs each, one run at a time
  results/posetsmc          PosetSMC (run_posetsmc.py), 30 runs per N
  results/posetsmc-timing   PosetSMC, 2 runs per N, one run at a time
  results/mrbayes-ss        MrBayes stepping-stone (tools/run_mrbayes.py), 30 runs per ngen
  mrbayes/primates_mcmc.nex.run{1,2}.t      MrBayes posterior sample

Outputs in figures/:

  results_logz.{pdf,png}        Fig. R1  log Z box plots at N = 1k to 30k, MrBayes SS band
  results_logz_time.{pdf,png}   Fig. R1b median log Z against wall time per run, MrBayes SS included
  results_logz_table.tex        Tab. R0  log Z mean (SD) per sampler and N, gap to MrBayes
  results_topologies.tex        Tab. R1  topology and clade probabilities at N = 30,000
  results_splits.{pdf,png}      Fig. R2  SMC against MrBayes clade frequencies, one panel per method
  results_treelength.{pdf,png}  Fig. R3  total tree length against MrBayes
  results_ages.{pdf,png}        Fig. R4  node ages of the MrBayes majority clades
  results_cost.tex              Tab. R2  wall time and peak memory per run

Usage, from the repository root:  python3 coreppl/models/tree-inference/smc/make_results_figures.py
"""
import collections
import json
import math
import os
import re
import sys

import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.ticker  # noqa: E402,F401

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(SCRIPT_DIR, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'tools'))
import mrbayes_clades as MB      # noqa: E402
import history_utils as H        # noqa: E402

RESULTS = os.path.join(SCRIPT_DIR, 'results')
OUT_DIR = os.path.join(SCRIPT_DIR, 'figures')
DATASET, NTAX = 'primates', 12
PRIMATES = 'primates'
TIMING = 'primates-timing'
POSET = 'posetsmc'
POSET_TIMING = 'posetsmc-timing'
MB_SS = 'mrbayes-ss'
MB_NGEN = 1000000           # the reference stepping-stone length


def experiment(model, n):
    return POSET if model == POSET else PRIMATES


def timing_runs(model, n):
    return run_dirs(POSET_TIMING if model == POSET else TIMING, model, n)


def mb_ss_runs(ngen=MB_NGEN):
    base = os.path.join(RESULTS, MB_SS, DATASET, 'ss', 'ngen%d' % ngen)
    out = []
    for r in sorted(os.listdir(base)) if os.path.isdir(base) else []:
        path = os.path.join(base, r, 'meta.json')
        if os.path.exists(path):
            with open(path) as fh:
                m = json.load(fh)
            if m.get('status') == 'ok' and m.get('logz') is not None:
                out.append(m)
    return out


def mb_ss_ngens():
    base = os.path.join(RESULTS, MB_SS, DATASET, 'ss')
    return sorted(int(d[4:]) for d in os.listdir(base) if d.startswith('ngen')) \
        if os.path.isdir(base) else []
N_MAIN = 30000
N_ALL = (300, 1000, 3000, 10000, 30000)
FIG_N = (300, 3000, 30000)                    # one N per decade in the figures and tables
FIG_NGEN = (10000, 100000, 1000000)           # likewise for MrBayes stepping-stone

METHODS = [  # (model, label, colour): grey = no rollout, blue = rollout; light = distance proposal
    (POSET,                                    'SMC (Java)',                                   '#b45f06'),
    ('coalescent-original',                    'SMC (CorePPL)',                                '#4d4d4d'),
    ('coalescent-original-dist',               'SMC (CorePPL) + distance',                     '#a6a6a6'),
    ('coalescent-original-lookahead',          'SMC (CorePPL) + rollout lookahead',            '#0b5394'),
    ('coalescent-original-lookahead-distpair', 'SMC (CorePPL) + distance + rollout lookahead', '#6fa8dc'),
]
C_MB = '#111111'
DARK = ('#4d4d4d', '#0b5394', '#b45f06')      # box colours that take a white median line
# Colour-free cues, so the figures survive grey printing (SMC and rollout lookahead have the
# same luminance, and so do their distance variants): marker shape = family, hollow marker =
# distance proposal, box hatch = family.
STYLE = {  # model: (marker, hollow, hatch)
    POSET:                                    ('D', False, '....'),
    'coalescent-original':                    ('o', False, ''),
    'coalescent-original-dist':               ('o', True,  ''),
    'coalescent-original-lookahead':          ('s', False, '////'),
    'coalescent-original-lookahead-distpair': ('s', True,  '////'),
}
MB_MARKER = 'X'


def _marker_kw(model, col):
    marker, hollow, _ = STYLE[model]
    return dict(marker=marker, mfc='white' if hollow else col, mec=col, mew=1.1)
MINUS = '−'


# ----------------------------------------------------------------------------- style

def _style():
    plt.rcParams.update({'font.family': 'serif', 'font.size': 9, 'axes.labelsize': 9,
                         'xtick.labelsize': 8, 'ytick.labelsize': 8, 'legend.fontsize': 8,
                         'hatch.linewidth': 0.7})


def _polish(ax, grid='y'):
    for s in ('top', 'right'):
        ax.spines[s].set_visible(False)
    ax.tick_params(colors='#222222')
    if grid:
        ax.grid(axis=grid, alpha=0.15, ls='--')
    ax.set_axisbelow(True)


def _save(fig, name):
    os.makedirs(OUT_DIR, exist_ok=True)
    for ext in ('pdf', 'png'):
        fig.savefig(os.path.join(OUT_DIR, '%s.%s' % (name, ext)), dpi=220, bbox_inches='tight')
    plt.close(fig)
    print('  saved figures/%s.pdf/.png' % name)


def _write(name, text):
    os.makedirs(OUT_DIR, exist_ok=True)
    with open(os.path.join(OUT_DIR, name), 'w') as fh:
        fh.write(text)
    print('  saved figures/%s' % name)


def fmt(v, d=1):
    return ('$-$' if v < 0 else '') + '{:,.{d}f}'.format(abs(v), d=d)


# ----------------------------------------------------------------------------- inputs

def run_dirs(experiment, model, n):
    base = os.path.join(RESULTS, experiment, DATASET, model, 'N%d' % n)
    if not os.path.isdir(base):
        return []
    out = []
    for s in sorted(os.listdir(base), key=lambda s: int(s[4:])):
        meta = os.path.join(base, s, 'meta.json')
        if os.path.exists(meta):
            with open(meta) as fh:
                if json.load(fh).get('status') == 'ok':
                    out.append(os.path.join(base, s))
    return out


def meta(od):
    with open(os.path.join(od, 'meta.json')) as fh:
        return json.load(fh)


def run_summary(od, ntax=NTAX):
    """Clade and topology frequencies of one run, cached next to its outputs."""
    sha = meta(od).get('binary_sha')
    cache = os.path.join(od, 'clades.json')
    if os.path.exists(cache):
        with open(cache) as fh:
            c = json.load(fh)
        if c.get('binary_sha') == sha:
            return c
    tops, ws = [], []
    with open(os.path.join(od, 'sp.txt')) as fh:
        next(fh)
        for line in fh:
            body, w = line.rsplit(' ', 1)
            cl = (frozenset(int(x) for x in g.split(',')) for g in re.findall(r'\[([0-9,]+)\]', body))
            tops.append(frozenset(c for c in cl if 1 < len(c) < ntax))
            ws.append(float(w))
    mx = max(ws)
    ex = [math.exp(w - mx) for w in ws]
    z = sum(ex)
    cf_, tf = collections.Counter(), collections.Counter()
    for t, e in zip(tops, ex):
        tf[t] += e / z
        for c in t:
            cf_[c] += e / z
    out = dict(binary_sha=sha,
               clades=[[sorted(c), p] for c, p in cf_.items()],
               topologies=[[[sorted(c) for c in sorted(t, key=lambda c: (len(c), sorted(c)))], p]
                           for t, p in tf.items() if p >= 1e-6])
    with open(cache, 'w') as fh:
        json.dump(out, fh)
    return out


def taxon_names():
    trans = MB.read_translate(MB.mcmc_tree_files(DATASET)[0])
    return {k - 1: v.replace('_', '. ') if v.startswith('M_') else v for k, v in trans.items()}


def mrbayes():
    """MrBayes MCMC after burn-in: clade freq, topology freq (pooled and per run), per-clade
    ages, tree lengths; and the stepping-stone log Z, mean and SD over independent runs."""
    files = MB.mcmc_tree_files(DATASET)
    _, clade_f, topo_f = MB.read_mcmc(files)
    topo_runs = [MB.read_mcmc([f])[2] for f in files]
    ages, lengths = collections.defaultdict(list), []
    for path in files:
        trees = []
        with open(path) as fh:
            for line in fh:
                m = re.match(r'\s*tree\s+\S+\s*=\s*(?:\[[^\]]*\]\s*)?(\(.*\));', line)
                if m:
                    trees.append(m.group(1))
        for nw in trees[int(MB.BURNIN * len(trees)):]:
            tree = H.parse_newick(nw)
            for c, h in H.clades_heights(tree):
                ages[c].append(h)
            lengths.append(_newick_length(tree))
    ss_runs = np.array([m['logz'] for m in mb_ss_runs()])
    if len(ss_runs) > 1:
        ss, ss_sd = float(ss_runs.mean()), float(ss_runs.std(ddof=1))
    else:                                  # no repeated runs: the single reference value
        ss, ss_sd = MB.reference(DATASET)[1].get('ss_logz'), None
    return dict(clades=clade_f, topos=topo_f, topo_runs=topo_runs, ages=ages,
                lengths=np.array(lengths), ss=ss, ss_sd=ss_sd, ss_runs=ss_runs)


def _newick_length(node):
    return 0.0 if node[0] == 'leaf' else sum(b + _newick_length(c) for c, b in node[1])


def poset_run(od):
    """One PosetSMC run -> (clade freq, topology freq, [(ages, tree length, weight)])."""
    trees, ws = [], []
    with open(os.path.join(od, 'particles.txt')) as fh:
        for line in fh:
            w, nw = line.rstrip('\n').split('\t', 1)
            # leaves are seq<row+1>; internal nodes carry names parse_newick does not read
            nw = re.sub(r'\)internal_[0-9_]+', ')', nw).replace('seq', '')
            trees.append(H.parse_newick(nw))
            ws.append(float(w))
    w = np.array(ws) / sum(ws)
    clade_f, topo_f, parts = collections.Counter(), collections.Counter(), []
    for tree, wi in zip(trees, w):
        ch = H.clades_heights(tree)
        topo = frozenset(c for c, _ in ch if 1 < len(c) < NTAX)
        topo_f[topo] += wi
        for c in topo:
            clade_f[c] += wi
        parts.append((dict(ch), _newick_length(tree), wi))
    return clade_f, topo_f, parts


def smc_samples(model, n=N_MAIN):
    """Pooled particles over runs: clade/topology freq (runs weighted equally), ages, lengths,
    weights; and the topology freq of each run."""
    runs = run_dirs(experiment(model, n), model, n)
    clade_f, topo_f = collections.Counter(), collections.Counter()
    ages, lengths, topo_runs = collections.defaultdict(list), [], []
    for od in runs:
        if model == POSET:
            cf, tf, parts = poset_run(od)
            for c, p in cf.items():
                clade_f[c] += p / len(runs)
            for t, p in tf.items():
                topo_f[t] += p / len(runs)
            topo_runs.append(tf)
            for a, length, wi in parts:
                for c, age in a.items():
                    ages[c].append((age, wi / len(runs)))
                lengths.append((length, wi / len(runs)))
            continue
        s = run_summary(od)
        for c, p in s['clades']:
            clade_f[frozenset(c)] += p / len(runs)
        tf = collections.Counter()
        for t, p in s['topologies']:
            topo_f[frozenset(frozenset(c) for c in t)] += p / len(runs)
            tf[frozenset(frozenset(c) for c in t)] += p
        topo_runs.append(tf)
        splits, ws = [], []
        with open(os.path.join(od, 'sp.txt')) as fh:
            for line in fh:
                m = re.match(r'\s*(\[.*\])\s+([-\d.eE+]+)', line)
                if m:
                    splits.append(json.loads(m.group(1)))
                    ws.append(float(m.group(2)))
        w = np.exp(np.array(ws) - max(ws))
        w /= w.sum() * len(runs)
        for sp, bl, wi in zip(splits, H.parse_tl_file(os.path.join(od, 'tl.txt')), w):
            for c, a in H.node_ages(H.rebuild_tree(sp), bl).items():
                ages[c].append((a, wi))
            lengths.append((sum(bl), wi))
    return dict(runs=len(runs), clades=clade_f, topos=topo_f, topo_runs=topo_runs, ages=ages,
                lengths=np.array(lengths) if lengths else np.zeros((0, 2)))


def wquantile(vals, w, q):
    i = np.argsort(vals)
    v, c = np.asarray(vals)[i], np.cumsum(np.asarray(w)[i])
    return np.interp(np.asarray(q) * c[-1], c, v)


GROUPS = {  # named clades, by taxon names
    frozenset({'Homo', 'Pan', 'Gorilla', 'Pongo'}): 'great apes',
    frozenset({'Homo', 'Pan', 'Gorilla', 'Pongo', 'Hylobates'}): 'apes',
    frozenset({'M. fuscata', 'M. mulatta', 'M. fascicularis', 'M. sylvanus'}): 'macaques',
}


def clade_label(c, names):
    c = frozenset(c)
    if len(c) == NTAX:
        return 'root'
    taxa = frozenset(names[i] for i in c)
    if taxa in GROUPS:
        return GROUPS[taxa]
    rest = frozenset(names[i] for i in set(range(NTAX)) - c)
    if rest == frozenset({'Tarsius', 'Lemur'}):
        return 'anthropoids'
    if rest == frozenset({'Tarsius', 'Lemur', 'Saimiri'}):
        return 'catarrhines'
    if len(c) <= 3:
        return ' + '.join(names[i] for i in sorted(c))
    rest = sorted(set(range(NTAX)) - c)
    return 'all but ' + ', '.join(names[i] for i in rest) if len(rest) <= 3 else '%d taxa' % len(c)


# ----------------------------------------------------------------------------- Fig. R1

def logz_data():
    data = {}
    for model, _, _ in METHODS:
        for n in N_ALL:
            v = [meta(od)['logz'] for od in run_dirs(experiment(model, n), model, n)]
            if v:
                data[(model, n)] = np.array(v)
    return data


def _reference(ax, mb, label_x=None):
    ss, sd = mb['ss'], mb['ss_sd']
    if sd:
        ax.axhspan(ss - 2 * sd, ss + 2 * sd, color='#e3e3e3', lw=0, zorder=0)
    ax.axhline(ss, color=C_MB, ls=':', lw=1.0, zorder=0)
    if label_x is not None:
        ax.text(label_x, ss + 0.8, 'MrBayes', fontsize=7.5, color=C_MB, va='bottom')


def _hatch_colour(col):
    # matplotlib draws the hatch in the edge colour: white on dark boxes, dark on light ones
    return 'white' if col in DARK else '#222222'


def _box(ax, vals, pos, width, col, fsize=3, hollow=False, hatch=''):
    ax.boxplot(vals, positions=pos, widths=width, patch_artist=True, whis=1.5, manage_ticks=False,
               medianprops=dict(color=col if hollow else ('white' if col in DARK else '#222222'),
                                lw=1.2),
               boxprops=dict(facecolor='white' if hollow else col, hatch=hatch,
                             edgecolor=_hatch_colour(col) if hatch else col, lw=0.8),
               whiskerprops=dict(color=col, lw=0.9), capprops=dict(color=col, lw=0.9),
               flierprops=dict(marker='o', ms=fsize, mfc='none', mec=col, mew=0.7))


CUT = 45   # nats below MrBayes where the y-axis is split: zoomed-in panel above, zoomed-out below


def _floor(lowest):
    """Bottom of the zoomed-out panel: a margin below the lowest value, rounded down to 50."""
    return 50 * math.floor((lowest - 15) / 50)


def _split_axes(figsize, ss, floor):
    """Two panels sharing x on either side of a broken y-axis: (ss - CUT, ss + 4) at full scale on
    top and (floor, ss - CUT) at a coarser scale below, so no y value is drawn twice."""
    fig, (hi, lo) = plt.subplots(2, 1, sharex=True, figsize=figsize,
                                 gridspec_kw=dict(height_ratios=[2.2, 1], hspace=0.07))
    hi.set_ylim(ss - CUT, ss + 4)
    lo.set_ylim(floor, ss - CUT)
    lo.yaxis.set_major_locator(matplotlib.ticker.MultipleLocator(100))
    _polish(hi, grid=None)
    _polish(lo, grid=None)
    hi.spines['bottom'].set_visible(False)
    hi.tick_params(axis='x', which='both', bottom=False, labelbottom=False)
    lo.spines['top'].set_visible(False)
    d = dict(marker=[(-1, -0.6), (1, 0.6)], markersize=8, ls='none', color='#222222', mec='#222222',
             mew=0.9, clip_on=False)
    hi.plot([0], [0], transform=hi.transAxes, **d)
    lo.plot([0], [1], transform=lo.transAxes, **d)
    return fig, hi, lo


SYMLIN = 5  # symlog layout: linear within +-SYMLIN nats of MrBayes, logarithmic beyond
LAYOUTS = ('split', 'symlog', 'panels')


def _layout(kind, figsize, ss, lowest):
    """Axes for one of the log Z layouts. Returns (fig, draw, ref, bottom, shift, legend_y):
    plot (value - shift) on every axis in draw, the MrBayes reference on ref, the x-axis label
    and legend on bottom.
      split   broken y-axis: full scale near MrBayes on top, coarse scale below (no repeats)
      symlog  one panel, y = log Z - MrBayes on a symmetric-log axis (linear near 0)
      panels  zoomed-out panel (whole range) beside a zoomed-in one (top CUT nats)"""
    if kind == 'split':
        fig, hi, lo = _split_axes(figsize, ss, _floor(lowest))
        return fig, [hi, lo], [hi], [lo], 0.0, -0.62
    if kind == 'symlog':
        fig, ax = plt.subplots(figsize=(figsize[0], figsize[1] - 0.4))
        ax.set_yscale('symlog', linthresh=SYMLIN, linscale=1.2)
        lo = lowest - ss
        ax.set_ylim(lo * 1.4, 4)
        ticks = [t for t in (0, -2, -5, -10, -30, -100, -300, -1000, -3000) if t >= lo * 1.4]
        ax.yaxis.set_major_locator(matplotlib.ticker.FixedLocator(ticks))
        ax.yaxis.set_minor_locator(matplotlib.ticker.NullLocator())
        ax.yaxis.set_major_formatter(matplotlib.ticker.FuncFormatter(
            lambda v, _: '0' if v == 0 else MINUS + '{:,g}'.format(-v)))
        _polish(ax, grid=None)
        return fig, [ax], [ax], [ax], ss, -0.2
    fig, (full, zoom) = plt.subplots(1, 2, figsize=(figsize[0] * 1.45, figsize[1] - 0.6),
                                     gridspec_kw=dict(width_ratios=[1, 1.3], wspace=0.22))
    full.set_ylim(_floor(lowest), ss + 4)
    full.yaxis.set_major_locator(matplotlib.ticker.MultipleLocator(100))
    zoom.set_ylim(ss - CUT, ss + 4)
    from matplotlib.patches import Rectangle
    full.add_patch(Rectangle((0, ss - CUT), 1, CUT + 4, transform=full.get_yaxis_transform(),
                             fill=False, ec='#555555', lw=0.8, ls='--', zorder=5))
    for a in (full, zoom):
        _polish(a, grid=None)
    return fig, [full, zoom], [full, zoom], [full, zoom], 0.0, -0.22


def _legend(ax, extra=(), ncol=3, y=-0.62, fig=None):
    from matplotlib.patches import Patch
    handles = [Patch(facecolor=col, hatch=STYLE[m][2],
                     edgecolor=_hatch_colour(col) if STYLE[m][2] else col) for m, _, col in METHODS]
    labels = [label for _, label, _ in METHODS]
    for h, l in extra:
        handles.append(h)
        labels.append(l)
    where = dict(loc='upper center', ncol=ncol, frameon=False, columnspacing=1.4, handlelength=1.4)
    if fig is not None:
        fig.legend(handles, labels, bbox_to_anchor=(0.5, -0.04), **where)
    else:
        ax.legend(handles, labels, bbox_to_anchor=(0.5, y), **where)


def fig_logz(mb, data, layout='split'):
    ss = mb['ss']
    print('\nFig. R1  log Z (MrBayes SS %.2f, SD %s over %d runs)'
          % (ss, '%.2f' % mb['ss_sd'] if mb['ss_sd'] else '--', len(mb['ss_runs'])))
    print('  %-36s %7s %4s %11s %7s %7s' % ('method', 'N', 'runs', 'mean', 'SD', 'gap'))
    for model, label, _ in METHODS:
        for n in N_ALL:
            v = data.get((model, n))
            if v is not None:
                print('  %-36s %7d %4d %11.2f %7.2f %+7.1f' % (label, n, len(v), v.mean(),
                                                             v.std(ddof=1), v.mean() - ss))

    shown = list(FIG_N)
    k = len(METHODS)
    width = 0.8 / k - 0.02
    _style()
    lowest = min(data[(m, n)].min() for m, _, _ in METHODS for n in shown if (m, n) in data)
    fig, draw, refs, bottoms, shift, legend_y = _layout(layout, (5.6, 4.0), ss, lowest)
    for a in refs:
        a.grid(axis='y', alpha=0.15, ls='--')
        _reference(a, dict(mb, ss=ss - shift), label_x=-0.48 if a is refs[-1] else None)
    for j, (model, label, col) in enumerate(METHODS):
        for i, n in enumerate(shown):
            if (model, n) not in data:
                continue
            x = i + (j - (k - 1) / 2) * (width + 0.02)
            for a in draw:                     # clipping splits a box that crosses the cut
                _box(a, [data[(model, n)] - shift], [x], width, col, hatch=STYLE[model][2])
    for ax in bottoms:
        ax.set_xticks(range(len(shown)))
        ax.set_xticklabels(['{:,}'.format(n) for n in shown])
        ax.set_xlim(-0.5, len(shown) - 0.5)
        ax.set_xlabel('number of particles $N$')
    ylabel = r'$\log Z$ ' + ('$-$ MrBayes (nats)' if shift else '')
    if layout == 'split':
        fig.text(-0.01, 0.5, ylabel, fontsize=9, rotation=90, va='center', ha='center')
    else:
        draw[0].set_ylabel(ylabel)
    _legend(bottoms[0], y=legend_y, ncol=3 if layout == 'panels' else 2,
            fig=fig if layout == 'panels' else None)
    _save(fig, 'results_logz' + ('' if layout == 'split' else '_' + layout))


# The time figure uses N in half-decade steps, per sampler, chosen so that every curve spans
# about 0.5-450 s (the samplers differ about tenfold in cost per particle).
TIME_NGEN = (10000, 30000, 100000, 300000, 1000000, 3000000, 5000000)


def fig_logz_time(mb, data, layout='split'):
    """Median log Z against wall time per run (one run at a time, log axis): one line per
    method through N_ALL (or MrBayes ngen). The y-axis is split at ss - CUT: full
    scale above, coarser below."""
    ss = mb['ss']
    _style()
    print('\nFig. R1b  wall time per run (s) and median log Z')
    allpts = []

    def series(label, col, points, mk, ls='-'):
        allpts.append((label, col, points, mk, ls))

    for model, label, col in METHODS:
        pts = []
        for n in N_ALL:
            t = [meta(od)['wall_s'] for od in timing_runs(model, n)]
            if t and (model, n) in data:
                pts.append((float(np.mean(t)), data[(model, n)], 'N=%d' % n))
        series(label, col, pts, _marker_kw(model, col))
    mb_pts = []
    for g in TIME_NGEN:
        runs = mb_ss_runs(g)
        if runs:
            mb_pts.append((float(np.mean([r['wall_s'] for r in runs])),
                           np.array([r['logz'] for r in runs]), 'ngen=%d' % g))
    series('MrBayes stepping-stone', C_MB, mb_pts, dict(marker=MB_MARKER, mfc=C_MB, mec=C_MB, mew=0.6),
           ls='--')

    lowest = min(float(np.median(p[1])) for s in allpts for p in s[2])
    fig, draw, refs, bottoms, shift, legend_y = _layout(layout, (5.2, 4.1), ss, lowest)
    for a in refs:
        _reference(a, dict(mb, ss=ss - shift))
    for label, col, points, mk, ls in allpts:
        t = np.array([p[0] for p in points])
        z = np.array([float(np.median(p[1])) for p in points])
        if layout == 'split':
            for (tt, _, tag), zz in zip(points, z):
                print('  %-36s %12s %9.1f s %10.2f' % (label, tag, tt, zz))
        for a in draw:
            a.plot(t, z - shift, color=col, ls=ls, lw=1.4, ms=4.5, **mk, label=label, zorder=3)
    for a in draw:
        a.set_xscale('log')
        a.grid(axis='both', alpha=0.15, ls='--')
        a.xaxis.set_major_formatter(matplotlib.ticker.FuncFormatter(lambda v, _: '{:,g}'.format(v)))
    for ax in bottoms:
        ax.set_xlabel('wall time per run (s)')
    ylabel = r'$\log Z$ ' + ('$-$ MrBayes ' if shift else '') + '(median over 30 runs)'
    if layout == 'split':
        fig.text(-0.01, 0.5, ylabel, fontsize=9, rotation=90, va='center', ha='center')
    else:
        draw[0].set_ylabel(ylabel)
    where = dict(loc='upper center', ncol=2 if layout != 'panels' else 3, frameon=False,
                 columnspacing=1.4, handlelength=2.4)
    if layout == 'panels':
        h, l = draw[0].get_legend_handles_labels()
        fig.legend(h, l, bbox_to_anchor=(0.5, -0.04), **where)
    else:
        bottoms[0].legend(bbox_to_anchor=(0.5, legend_y), **where)
    _save(fig, 'results_logz_time' + ('' if layout == 'split' else '_' + layout))


# ----------------------------------------------------------------------------- Tab. R0

def tab_logz(mb, data):
    def fmt(v, d=1):                     # no thousands separator for log Z
        return ('$-$' if v < 0 else '') + '%.*f' % (d, abs(v))
    ss = mb['ss']
    ns = list(FIG_N)
    rows = []
    for model, label, _ in METHODS:
        r, last = [label], None
        for n in ns:
            v = data.get((model, n))
            if v is not None:
                r.append('%s (%.1f)' % (fmt(v.mean()), v.std(ddof=1)))
                last = v.mean()
            else:
                r.append('--')
        r.append(fmt(last - ss) if last is not None else '--')
        rows.append(r)
    head = ' & '.join(['method'] + ['$N = %s$' % '{:,}'.format(n).replace(',', '{,}') for n in ns]
                      + ['gap at $N = %s$' % '{:,}'.format(ns[-1]).replace(',', '{,}')])
    ref = fmt(ss, 2) + (' (%.2f)' % mb['ss_sd'] if mb['ss_sd'] else '')
    tex = ['% Generated by smc/make_results_figures.py -- do not edit by hand.',
           '\\begin{tabular}{l' + 'r' * (len(ns) + 1) + '}', '\\toprule', head + ' \\\\', '\\midrule']
    tex += [' & '.join(r) + ' \\\\' for r in rows]
    tex += ['\\midrule', 'MrBayes (stepping-stone) & \\multicolumn{%d}{c}{%s} & \\\\' % (len(ns), ref)]
    ex = exact_posterior(mb)
    if ex:                               # sum over the ranked histories of T1-T3 (exact_topo/)
        tex.append('Enumerated histories ($T_1$--$T_%d$) & \\multicolumn{%d}{c}{%s (%.2f)} & \\\\'
                   % (len(ex['topos']), len(ns), fmt(ex['logz'], 2), ex['logz_sd']))
    tex += ['\\bottomrule', '\\end{tabular}', '']
    _write('results_logz_table.tex', '\n'.join(tex))


# ----------------------------------------------------------------------------- Tab. R1

def _exact_logz_sd(r, nboot=2000):
    """Monte Carlo SD of log p(D) summed over the enumerated topologies: bootstrap over the
    repeats of each refined history (as refine_exact_topo.py does for the posterior)."""
    rng = np.random.default_rng(0)
    out = []
    for _ in range(nboot):
        l = []
        for t in r['T']:
            ph = list(t['per_history'])
            for hi, v in t['refined'].items():
                s = rng.choice(v, len(v))
                ph[int(hi)] = np.logaddexp.reduce(s) - np.log(len(s))
            l.append(np.logaddexp.reduce(ph))
        out.append(np.logaddexp.reduce(l))
    return float(np.std(out))


def exact_posterior(mb):
    """Posterior of the top MrBayes topologies from enumerating their ranked histories (exact_topo/):
    {'topos': {topology: p}, 'sd': {topology: Monte Carlo SD}}, or None if not computed."""
    for path in (os.path.join(RESULTS, 'exact', 'results_refined_N30000.json'),
                 os.path.join(SCRIPT_DIR, 'exact_topo', 'results_refined_N30000.json')):
        if os.path.exists(path):
            with open(path) as fh:
                r = json.load(fh)
            # refine_exact_topo.py takes the topologies in this order
            tops = [t for t, _ in sorted(mb['topos'].items(), key=lambda kv: -kv[1])][:len(r['posterior_top3'])]
            return dict(topos=dict(zip(tops, r['posterior_top3'])),
                        sd=dict(zip(tops, r['posterior_sd'])),
                        logz=r['log_pD_top3'], logz_sd=_exact_logz_sd(r))
    return None


def tab_topologies(mb, smc, names):
    mb_top = sorted(mb['topos'].items(), key=lambda kv: -kv[1])
    tk = [t for t, p in mb_top if p >= 0.01]
    # The plain-SMC topology (C1): the most probable plain-SMC topology outside MrBayes' set.
    plain = smc['coalescent-original']['topos']
    c1 = max((t for t in plain if t not in tk), key=lambda t: plain[t], default=None)
    cols = [('$T_%d$' % (i + 1), t) for i, t in enumerate(tk)] + ([('$C_1$', c1)] if c1 else [])
    tl = frozenset(i for i, n in names.items() if n in ('Tarsius', 'Lemur'))
    majority = [c for c, p in mb['clades'].items() if p > 0.5]

    # Reference for TV: the enumerated-history posterior of the top MrBayes topologies (exact_topo/),
    # or MrBayes itself if that has not been computed.
    ex = exact_posterior(mb)
    ref = ex['topos'] if ex else mb['topos']

    def row(label, topo_f, clade_f, topo_runs, mcmc=False):
        tv = 0.5 * sum(abs(topo_f.get(t, 0) - ref.get(t, 0)) for t in set(topo_f) | set(ref))
        rec = sum(clade_f.get(c, 0) > 0.5 for c in majority)
        cells = []
        for _, t in cols:
            p = topo_f.get(t, 0.0)
            per = np.array([r.get(t, 0.0) for r in topo_runs])
            # the error of the pooled value: half the run1-run2 difference for MrBayes,
            # the SD over runs for the samplers
            e = abs(per[0] - per[1]) / 2 if mcmc else (per.std(ddof=1) if len(per) > 1 else 0)
            if mcmc:                      # always shown: the reference has an error too
                cells.append('%.2f (%s)' % (p, '$<$0.01' if e < 0.005 else '%.2f' % e))
            else:
                cells.append('%.2f' % p if e < 0.005 else '%.2f (%.2f)' % (p, e))
        return [label] + cells + ['%.2f' % clade_f.get(tl, 0.0), '%.2f' % tv,
                                  '%d/%d' % (rec, len(majority))]

    rows = []
    if ex:
        exact_clades = collections.Counter()
        for t, p in ex['topos'].items():
            for c in t:
                exact_clades[c] += p
        cells = ['%.2f (%s)' % (ex['topos'][t], '$<$0.01' if ex['sd'][t] < 0.005 else '%.2f' % ex['sd'][t])
                 if t in ex['topos'] else '0.00' for _, t in cols]
        rows.append(['Enumerated histories ($T_1$--$T_%d$)' % len(ex['topos'])] + cells +
                    ['%.2f' % exact_clades.get(tl, 0.0), '0.00',
                     '%d/%d' % (sum(exact_clades.get(c, 0) > 0.5 for c in majority), len(majority))])
    rows.append(row('MrBayes', mb['topos'], mb['clades'], mb['topo_runs'], mcmc=True))
    for model, label, _ in METHODS:
        s = smc[model]
        rows.append(row(label, s['topos'], s['clades'], s['topo_runs']))
    head = ['method'] + [c for c, _ in cols] + ['Tarsius+Lemur', 'TV to enum.' if ex else 'TV', 'clades']

    print('\nTab. R1  topologies at N = %d (pooled over runs; (SD over runs))' % N_MAIN)
    for c, t in cols:
        print('  %-6s %s' % (c.strip('$'), '  '.join(clade_label(x, names) for x in
                                                     sorted(t, key=len) if len(x) >= 9)))
    print('  ' + ' | '.join(head))
    for r in rows:
        print('  ' + ' | '.join(r))

    tex = ['% Generated by smc/make_results_figures.py -- do not edit by hand.',
           '\\begin{tabular}{l' + 'r' * (len(head) - 1) + '}', '\\toprule',
           ' & '.join(head) + ' \\\\', '\\midrule']
    nref = 2 if ex else 1                 # reference rows above the rule
    tex += [' & '.join(r) + ' \\\\' + ('\n\\midrule' if i == nref - 1 else '') for i, r in enumerate(rows)]
    tex += ['\\bottomrule', '\\end{tabular}', '']
    _write('results_topologies.tex', '\n'.join(tex))


# ----------------------------------------------------------------------------- Fig. R2

def fig_splits(mb, smc, names):
    _style()
    fig, axes = plt.subplots(2, 3, figsize=(7.0, 4.9), sharex=True, sharey=True)
    for ax, (model, label, col) in zip(axes.ravel(), METHODS):
        s = smc[model]['clades']
        keys = [c for c in set(s) | set(mb['clades'])
                if 1 < len(c) < NTAX and max(s.get(c, 0), mb['clades'].get(c, 0)) >= 0.01]
        x = np.array([mb['clades'].get(c, 0) for c in keys])
        y = np.array([s.get(c, 0) for c in keys])
        ax.plot([0, 1], [0, 1], color='#bbbbbb', lw=0.9, zorder=1)
        ax.scatter(x, y, s=22, color='#222222', alpha=0.85, edgecolor='white', lw=0.5, zorder=3)
        for c, xi, yi in zip(keys, x, y):
            if abs(xi - yi) > 0.3:
                ax.annotate(clade_label(c, names), xy=(xi, yi), fontsize=6.5, color='#333333',
                            xytext=(6 if xi < 0.5 else -6, 6 if yi < 0.5 else -8),
                            textcoords='offset points', ha='left' if xi < 0.5 else 'right')
        ax.set_title(label.replace(') + ', ')\n+ '), fontsize=8.5, color='#222222')
        ax.set_xlim(-0.04, 1.04)
        ax.set_ylim(-0.04, 1.04)
        ax.set_aspect('equal')
        _polish(ax, grid='both')
    for ax in axes.ravel()[len(METHODS):]:
        ax.set_visible(False)
    for ax in axes[1]:
        ax.set_xlabel('MrBayes clade frequency')
    # the hidden sixth panel leaves the top-right panel without a labelled x axis
    axes[0, 2].xaxis.set_tick_params(labelbottom=True)
    axes[0, 2].set_xlabel('MrBayes clade frequency')
    for ax in axes[:, 0]:
        ax.set_ylabel('sampler clade frequency')
    fig.tight_layout()
    _save(fig, 'results_splits')


# ----------------------------------------------------------------------------- Fig. R3

SHORT = {POSET: 'SMC (Java)', 'coalescent-original': 'SMC (CorePPL)',
         'coalescent-original-dist': 'SMC (CorePPL)\n+ distance',
         'coalescent-original-lookahead': 'SMC (CorePPL)\n+ rollout',
         'coalescent-original-lookahead-distpair': 'SMC (CorePPL)\n+ distance + rollout'}


def fig_tree_length(mb, smc):
    """Total tree length: the sum of all branch lengths, in expected substitutions per site."""
    _style()
    fig, axa = plt.subplots(figsize=(4.6, 3.2))
    series = [('MrBayes', mb['lengths'], None, C_MB)]
    for model, label, col in METHODS:
        L = smc[model]['lengths']
        series.append((label, L[:, 0], L[:, 1], col))
    print('\nFig. R3  tree length: mean [95%]')
    for i, (label, v, w, col) in enumerate(series):
        w = np.ones(len(v)) / len(v) if w is None else w
        lo, md, hi = wquantile(v, w, [0.025, 0.5, 0.975])
        mean = float(np.sum(v * w) / np.sum(w))
        print('  %-36s %.4f [%.4f, %.4f]' % (label, mean, lo, hi))
        # resample by weight so the violin shows the weighted distribution
        draw = np.random.default_rng(i).choice(v, size=min(20000, len(v)), p=w / w.sum())
        vp = axa.violinplot([draw], positions=[i], widths=0.8, showextrema=False)
        for b in vp['bodies']:
            b.set_facecolor(col)
            b.set_alpha(0.45)
            b.set_edgecolor('none')
        axa.plot([i, i], [lo, hi], color=col, lw=1.0)
        axa.plot(i, md, 'o', color=col, ms=3.5)
    axa.set_xticks(range(len(series)))
    axa.set_xticklabels(['MrBayes'] + [SHORT[m] for m, _, _ in METHODS], fontsize=7, rotation=35,
                        ha='right', rotation_mode='anchor')
    axa.set_ylabel('tree length (substitutions per site)')
    _polish(axa)
    fig.tight_layout()
    _save(fig, 'results_treelength')


def fig_node_ages(mb, smc, names):
    """Mean age and 95% interval of each MrBayes majority clade, for every sampler at N_MAIN,
    relative to the MrBayes mean age of that clade (the ages span a factor of ten). A sampler
    with no particle containing a clade has no interval for it."""
    _style()
    clades = sorted([c for c, p in mb['clades'].items() if p > 0.5] + [frozenset(range(NTAX))],
                    key=lambda c: np.mean(mb['ages'][c]))
    arms = [('MrBayes', None, C_MB)] + [(lab, m, col) for m, lab, col in METHODS]
    step = 0.8 / len(arms)
    fig, ax = plt.subplots(figsize=(6.0, 0.42 * len(clades) + 1.0))
    print('\nFig. R4  node ages: mean [95%]')
    for k, c in enumerate(clades):
        ref = float(np.mean(mb['ages'][c]))
        line = '  %-40s' % clade_label(c, names)[:40]
        for j, (lab, model, col) in enumerate(arms):
            if model is None:
                v = np.array(mb['ages'][c])
                w = np.ones(len(v))
            else:
                a = np.array(smc[model]['ages'].get(c, []))
                if not len(a):
                    line += '  %-24s' % '--'
                    continue
                v, w = a[:, 0], a[:, 1]
            lo, hi = wquantile(v, w, [0.025, 0.975])
            mean = float(np.sum(v * w) / np.sum(w))
            y = k + (j - (len(arms) - 1) / 2) * step
            if model is None:
                ax.fill_between([lo / ref, hi / ref], k - 0.45, k + 0.45, color='0.92', lw=0, zorder=0)
            ax.plot([lo / ref, hi / ref], [y, y], color=col, lw=1.3, solid_capstyle='butt')
            mk = dict(marker=MB_MARKER, mfc=col, mec=col) if model is None else _marker_kw(model, col)
            ax.plot(mean / ref, y, ls='none', ms=3.8, label=lab if k == 0 else None, **mk)
            line += '  %.4f [%.4f,%.4f]' % (mean, lo, hi)
        print(line)
    ax.axvline(1.0, color='0.6', lw=0.6, ls=':', zorder=0)
    ax.set_yticks(range(len(clades)))
    ax.set_yticklabels([clade_label(c, names) for c in clades], fontsize=7)
    ax.set_ylim(len(clades) - 0.5, -0.5)
    ax.set_xlabel('node age / MrBayes mean node age')
    ax.legend(loc='lower center', bbox_to_anchor=(0.5, 1.0), ncol=3, frameon=False, fontsize=7)
    _polish(ax, grid='x')
    fig.tight_layout()
    _save(fig, 'results_ages')




# ----------------------------------------------------------------------------- Tab. R2

COST_N = FIG_N


def tab_cost():
    rows = []
    for model, label, _ in METHODS:
        r = [label]
        for n in COST_N:
            ms = [meta(od) for od in timing_runs(model, n)]
            if ms:
                rss = [m['peak_rss_mb'] for m in ms if m.get('peak_rss_mb') is not None]
                r += ['%.1f' % np.mean([m['wall_s'] for m in ms]),
                      '%.0f' % np.mean(rss) if rss else '--']
            else:
                r += ['--', '--']
        rows.append(r)
    mb = mb_ss_runs()
    mb_row = ['MrBayes stepping-stone (%s gen.)' % '{:,}'.format(MB_NGEN).replace(',', '{,}'),
              '\\multicolumn{%d}{c}{%s s}' % (2 * len(COST_N),
                                              '%.1f' % np.mean([m['wall_s'] for m in mb]) if mb else '--')]
    print('\nTab. R2  cost per run (one run at a time): time s, memory MB at N = %s'
          % ', '.join(map(str, COST_N)))
    for r in rows:
        print('  %-36s ' % r[0] + ' '.join('%9s' % x for x in r[1:]))
    print('  %-36s %s' % ('MrBayes SS', mb_row[1]))
    nhead = ' & '.join('\\multicolumn{2}{c}{$N = %s$}' % '{:,}'.format(n).replace(',', '{,}')
                       for n in COST_N)
    rules = ''.join('\\cmidrule(lr){%d-%d}' % (2 + 2 * i, 3 + 2 * i) for i in range(len(COST_N)))
    tex = ['% Generated by smc/make_results_figures.py -- do not edit by hand.',
           '\\begin{tabular}{l' + 'rr' * len(COST_N) + '}', '\\toprule',
           ' & ' + nhead + ' \\\\', rules,
           'method' + ' & time (s) & memory (MB)' * len(COST_N) + ' \\\\', '\\midrule']
    tex += [' & '.join(r) + ' \\\\' for r in rows]
    tex += ['\\midrule', ' & '.join(mb_row) + ' \\\\', '\\bottomrule', '\\end{tabular}', '']
    _write('results_cost.tex', '\n'.join(tex))


def main():
    names = taxon_names()
    mb = mrbayes()
    print('MrBayes: %d trees after burn-in; SS log Z %.2f' % (len(mb['lengths']), mb['ss']))
    smc = {m: smc_samples(m) for m, _, _ in METHODS}
    for m, label, _ in METHODS:
        print('  %-36s %d runs at N = %d' % (label, smc[m]['runs'], N_MAIN))
    data = logz_data()
    for layout in LAYOUTS:            # 'split' is the paper figure; the others are alternatives
        fig_logz(mb, data, layout)
        fig_logz_time(mb, data, layout)
    tab_logz(mb, data)
    tab_topologies(mb, smc, names)
    fig_splits(mb, smc, names)
    fig_tree_length(mb, smc)
    fig_node_ages(mb, smc, names)
    tab_cost()


if __name__ == '__main__':
    main()
