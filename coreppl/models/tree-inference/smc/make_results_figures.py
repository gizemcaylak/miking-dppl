#!/usr/bin/env python3
"""Results-section figures and tables for the primates dataset.

Reads finished runs only; it runs no model. Inputs (tools/run_grid.py experiments):

  results/primates-check-100   N = 100     10 runs per method
  results/primates-check       N = 1,000   10 runs per method
  results/primates-check-10k   N = 10,000  10 runs per method
  results/primates-timing      N = 1k, 10k  2 runs per method, one run at a time
  results/primates-distpair-m3{,-timing}    the same for lookahead + distance (m = 3,
                                            no topology moves)
  mrbayes/primates_mcmc.nex.run{1,2}.t      MrBayes posterior sample

Outputs in figures/:

  results_logz.{pdf,png}        Fig. R1  log Z box plots at N = 1k and 10k, MrBayes SS line
  results_logz_table.tex        Tab. R0  log Z mean (SD) per sampler and N, gap to MrBayes
  results_topologies.tex        Tab. R1  topology and clade probabilities at N = 10,000
  results_splits.{pdf,png}      Fig. R2  SMC against MrBayes clade frequencies, one panel per method
  results_treelength.{pdf,png}  Fig. R3  total tree length against MrBayes
  (fig_node_ages draws node ages against MrBayes; not called for now)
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

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(SCRIPT_DIR, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'tools'))
import lookahead_grid as LG      # noqa: E402  run_summary: per-run clade/topology frequencies
import mrbayes_clades as MB      # noqa: E402
import history_utils as H        # noqa: E402

RESULTS = os.path.join(SCRIPT_DIR, 'results')
OUT_DIR = os.path.join(SCRIPT_DIR, 'figures')
DATASET, NTAX = 'primates', 12
EXPERIMENTS = {100: 'primates-check-100', 1000: 'primates-check', 10000: 'primates-check-10k'}
TIMING = 'primates-timing'
# Lookahead + distance was rerun with m = 3 and no topology moves, so that it differs
# from lookahead only in the pair proposal; its runs live in their own experiments.
OVERRIDE = {'coalescent-original-lookahead-distpair': ('primates-distpair-m3',
                                                       'primates-distpair-m3-timing')}


def experiment(model, n):
    return OVERRIDE[model][0] if model in OVERRIDE else EXPERIMENTS[n]


def timing_experiment(model):
    return OVERRIDE[model][1] if model in OVERRIDE else TIMING
N_MAIN = 10000

METHODS = [  # (model, label, colour): grey = no rollout, blue = rollout; light = distance proposal
    ('coalescent-original',                    'SMC',                                '#4d4d4d'),
    ('coalescent-original-dist',               'SMC + distance',                     '#a6a6a6'),
    ('coalescent-original-lookahead',          'SMC + rollout lookahead',            '#0b5394'),
    ('coalescent-original-lookahead-distpair', 'SMC + distance + rollout lookahead', '#6fa8dc'),
]
# Fig. R1 also separates the proposals by marker and line: filled/solid = uniform, open/dashed = distance.
MARK = {'coalescent-original': ('o', '-', True), 'coalescent-original-dist': ('s', '--', False),
        'coalescent-original-lookahead': ('o', '-', True),
        'coalescent-original-lookahead-distpair': ('s', '--', False)}
C_MB = '#111111'
MINUS = '−'


# ----------------------------------------------------------------------------- style

def _style():
    plt.rcParams.update({'font.family': 'serif', 'font.size': 9, 'axes.labelsize': 9,
                         'xtick.labelsize': 8, 'ytick.labelsize': 8, 'legend.fontsize': 8})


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


def taxon_names():
    trans = MB.read_translate(MB.mcmc_tree_files(DATASET)[0])
    return {k - 1: v.replace('_', '. ') if v.startswith('M_') else v for k, v in trans.items()}


def mrbayes():
    """MrBayes MCMC after burn-in: clade freq, topology freq, per-clade ages, tree lengths."""
    files = MB.mcmc_tree_files(DATASET)
    _, clade_f, topo_f = MB.read_mcmc(files)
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
    return dict(clades=clade_f, topos=topo_f, ages=ages, lengths=np.array(lengths),
                ss=MB.reference(DATASET)[1].get('ss_logz'))


def _newick_length(node):
    return 0.0 if node[0] == 'leaf' else sum(b + _newick_length(c) for c, b in node[1])


def smc_samples(model, n=N_MAIN):
    """Pooled particles over runs: clade/topology freq (runs weighted equally), ages, lengths, weights."""
    runs = run_dirs(experiment(model, n), model, n)
    clade_f, topo_f = collections.Counter(), collections.Counter()
    ages, lengths = collections.defaultdict(list), []
    for od in runs:
        s = LG.run_summary(od, NTAX)
        for c, p in s['clades']:
            clade_f[frozenset(c)] += p / len(runs)
        for t, p in s['topologies']:
            topo_f[frozenset(frozenset(c) for c in t)] += p / len(runs)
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
    return dict(runs=len(runs), clades=clade_f, topos=topo_f, ages=ages,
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

def fig_logz(mb):
    ss = mb['ss']
    data = {}
    for model, label, _ in METHODS:
        for n in EXPERIMENTS:
            v = [meta(od)['logz'] for od in run_dirs(experiment(model, n), model, n)]
            if v:
                data[(model, n)] = np.array(v)
    print('\nFig. R1  log Z (MrBayes SS %.2f)' % ss)
    print('  %-36s %7s %4s %11s %7s %7s' % ('method', 'N', 'runs', 'mean', 'SD', 'gap'))
    for model, label, _ in METHODS:
        for n in EXPERIMENTS:
            v = data.get((model, n))
            if v is not None:
                print('  %-36s %7d %4d %11.2f %7.2f %+7.1f' % (label, n, len(v), v.mean(),
                                                             v.std(ddof=1), v.mean() - ss))

    ns = sorted(EXPERIMENTS)
    width = 0.18
    offs = dict(zip([m for m, _, _ in METHODS], (np.arange(len(METHODS)) - 1.5) * (width + 0.03)))

    def draw(ax, nsel, fsize):
        for model, label, col in METHODS:
            pos, vals = [], []
            for i, n in enumerate(ns):
                if n in nsel and (model, n) in data:
                    pos.append(i + offs[model])
                    vals.append(data[(model, n)])
            bp = ax.boxplot(vals, positions=pos, widths=width, patch_artist=True, whis=1.5,
                            medianprops=dict(color='white' if col in ('#4d4d4d', '#0b5394') else '#222222',
                                             lw=1.2),
                            boxprops=dict(facecolor=col, edgecolor=col, lw=0.8),
                            whiskerprops=dict(color=col, lw=0.9), capprops=dict(color=col, lw=0.9),
                            flierprops=dict(marker='o', ms=fsize, mfc='none', mec=col, mew=0.7))
        ax.axhline(ss, color=C_MB, ls=':', lw=1.0, zorder=0)

    _style()
    shown = [n for n in ns if n >= 1000]          # N = 100 is too spread out to share the axis
    fig, ax = plt.subplots(figsize=(5.2, 3.2))
    draw(ax, shown, 3)
    ax.set_xticks(range(1, len(ns)))
    ax.set_xticklabels(['{:,}'.format(n) for n in shown])
    ax.set_xlim(0.45, len(ns) - 0.55)
    ax.set_xlabel('number of particles $N$')
    ax.set_ylabel(r'$\log \hat{Z}$')
    ax.text(0.47, ss + 0.8, 'MrBayes', fontsize=7.5, color=C_MB, va='bottom')
    _polish(ax)

    from matplotlib.patches import Patch
    ax.legend([Patch(facecolor=col, edgecolor=col) for _, _, col in METHODS],
              [label for _, label, _ in METHODS], loc='upper center',
              bbox_to_anchor=(0.5, -0.22), ncol=2, frameon=False, columnspacing=1.6)
    _save(fig, 'results_logz')


# ----------------------------------------------------------------------------- Tab. R0

def tab_logz(mb):
    def fmt(v, d=1):                     # no thousands separator for log Z
        return ('$-$' if v < 0 else '') + '%.*f' % (d, abs(v))
    ss = mb['ss']
    ns = sorted(EXPERIMENTS)
    rows = []
    for model, label, _ in METHODS:
        r, last = [label], None
        for n in ns:
            v = np.array([meta(od)['logz'] for od in run_dirs(experiment(model, n), model, n)])
            if len(v):
                r.append('%s (%.1f)' % (fmt(v.mean()), v.std(ddof=1)))
                last = v.mean()
            else:
                r.append('--')
        r.append(fmt(last - ss) if last is not None else '--')
        rows.append(r)
    head = ' & '.join(['method'] + ['$N = %s$' % '{:,}'.format(n).replace(',', '{,}') for n in ns]
                      + ['gap at $N = %s$' % '{:,}'.format(ns[-1]).replace(',', '{,}')])
    tex = ['% Generated by smc/make_results_figures.py -- do not edit by hand.',
           '\\begin{tabular}{l' + 'r' * (len(ns) + 1) + '}', '\\toprule', head + ' \\\\', '\\midrule']
    tex += [' & '.join(r) + ' \\\\' for r in rows]
    tex += ['\\midrule', 'MrBayes (stepping-stone) & \\multicolumn{%d}{c}{%s} & \\\\' % (len(ns), fmt(ss, 2)),
            '\\bottomrule', '\\end{tabular}', '']
    _write('results_logz_table.tex', '\n'.join(tex))


# ----------------------------------------------------------------------------- Tab. R1

def tab_topologies(mb, smc, names):
    mb_top = sorted(mb['topos'].items(), key=lambda kv: -kv[1])
    tk = [t for t, p in mb_top if p >= 0.01]
    # The plain-SMC topology (C1): the most probable plain-SMC topology outside MrBayes' set.
    plain = smc[METHODS[0][0]]['topos']
    c1 = max((t for t in plain if t not in tk), key=lambda t: plain[t], default=None)
    cols = [('$T_%d$' % (i + 1), t) for i, t in enumerate(tk)] + ([('$C_1$', c1)] if c1 else [])
    tl = frozenset(i for i, n in names.items() if n in ('Tarsius', 'Lemur'))
    majority = [c for c, p in mb['clades'].items() if p > 0.5]

    def row(label, topo_f, clade_f):
        tv = 0.5 * sum(abs(topo_f.get(t, 0) - mb['topos'].get(t, 0)) for t in set(topo_f) | set(mb['topos']))
        rec = sum(clade_f.get(c, 0) > 0.5 for c in majority)
        return [label] + ['%.2f' % topo_f.get(t, 0.0) for _, t in cols] + \
               ['%.2f' % clade_f.get(tl, 0.0), '%.2f' % tv,
                '%d/%d' % (rec, len(majority))]

    rows = [row('MrBayes', mb['topos'], mb['clades'])]
    for model, label, _ in METHODS:
        s = smc[model]
        rows.append(row(label, s['topos'], s['clades']))
    head = ['method'] + [c for c, _ in cols] + ['Tarsius+Lemur', 'TV', 'clades']

    print('\nTab. R1  topologies at N = %d (pooled over runs)' % N_MAIN)
    for c, t in cols:
        print('  %-6s %s' % (c.strip('$'), '  '.join(clade_label(x, names) for x in
                                                     sorted(t, key=len) if len(x) >= 9)))
    print('  ' + ' | '.join(head))
    for r in rows:
        print('  ' + ' | '.join(r))

    tex = ['% Generated by smc/make_results_figures.py -- do not edit by hand.',
           '\\begin{tabular}{l' + 'r' * (len(head) - 1) + '}', '\\toprule',
           ' & '.join(head) + ' \\\\', '\\midrule']
    tex += [' & '.join(r) + ' \\\\' + ('\n\\midrule' if i == 0 else '') for i, r in enumerate(rows)]
    tex += ['\\bottomrule', '\\end{tabular}', '']
    _write('results_topologies.tex', '\n'.join(tex))


# ----------------------------------------------------------------------------- Fig. R2

def fig_splits(mb, smc, names):
    _style()
    fig, axes = plt.subplots(2, 2, figsize=(5.6, 5.4), sharex=True, sharey=True)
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
        ax.set_title(label, fontsize=9, color='#222222')
        ax.set_xlim(-0.04, 1.04)
        ax.set_ylim(-0.04, 1.04)
        ax.set_aspect('equal')
        _polish(ax, grid='both')
    for ax in axes[1]:
        ax.set_xlabel('MrBayes clade frequency')
    for ax in axes[:, 0]:
        ax.set_ylabel('SMC clade frequency')
    fig.tight_layout()
    _save(fig, 'results_splits')


# ----------------------------------------------------------------------------- Fig. R3

def fig_tree_length(mb, smc):
    """Total tree length: the sum of all branch lengths, in expected substitutions per site."""
    _style()
    fig, axa = plt.subplots(figsize=(4.2, 3.2))
    series = [('MrBayes', mb['lengths'], None, C_MB)]
    for model, label, col in METHODS:
        L = smc[model]['lengths']
        series.append((label, L[:, 0], L[:, 1], col))
    print('\nFig. R3  tree length: mean [95%]')
    for i, (label, v, w, col) in enumerate(series):
        w = np.ones(len(v)) / len(v) if w is None else w
        lo, md, hi = wquantile(v, w, [0.025, 0.5, 0.975])
        mean = float(np.sum(v * w) / np.sum(w))
        print('  %-28s %.4f [%.4f, %.4f]' % (label, mean, lo, hi))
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
    axa.set_xticklabels(['MrBayes', 'SMC', 'SMC + distance', 'SMC + rollout',
                         'SMC + distance\n+ rollout'], fontsize=7, rotation=35, ha='right',
                        rotation_mode='anchor')
    axa.set_ylabel('tree length (substitutions per site)')
    _polish(axa)
    fig.tight_layout()
    _save(fig, 'results_treelength')


def fig_node_ages(mb, smc, names):
    """Mean age and 95% interval of each MrBayes majority clade (not in the paper for now)."""
    _style()
    fig, axb = plt.subplots(figsize=(4.6, 3.4))
    clades = sorted([c for c, p in mb['clades'].items() if p > 0.5] + [frozenset(range(NTAX))],
                    key=lambda c: np.mean(mb['ages'][c]))
    arms = [('MrBayes', None, C_MB)] + [(lab, m, col) for m, lab, col in METHODS[2:]]
    print('\nNode ages: mean [95%]')
    for k, c in enumerate(clades):
        line = '  %-40s' % clade_label(c, names)[:40]
        for j, (lab, model, col) in enumerate(arms):
            if model is None:
                v = np.array(mb['ages'][c])
                w = np.ones(len(v))
            else:
                a = np.array(smc[model]['ages'].get(c, []))
                if not len(a):
                    continue
                v, w = a[:, 0], a[:, 1]
            lo, hi = wquantile(v, w, [0.025, 0.975])
            mean = float(np.sum(v * w) / np.sum(w))
            y = k + (j - 1) * 0.22
            axb.plot([lo, hi], [y, y], color=col, lw=1.4, solid_capstyle='butt')
            axb.plot(mean, y, 'o', color=col, ms=3.2, label=lab if k == 0 else None)
            line += '  %.4f [%.4f,%.4f]' % (mean, lo, hi)
        print(line)
    axb.set_yticks(range(len(clades)))
    axb.set_yticklabels([clade_label(c, names) for c in clades], fontsize=7)
    axb.set_xlabel('node age (substitutions per site)')
    axb.legend(loc='lower right', frameon=False, fontsize=7)
    _polish(axb, grid='x')
    fig.tight_layout()
    _save(fig, 'results_ages')


# ----------------------------------------------------------------------------- Tab. R2

def tab_cost():
    rows = []
    for model, label, _ in METHODS:
        r = [label]
        for n in (1000, 10000):
            ms = [meta(od) for od in run_dirs(timing_experiment(model), model, n)]
            if ms:
                r += ['%.1f' % np.mean([m['wall_s'] for m in ms]),
                      '%.0f' % np.mean([m['peak_rss_mb'] for m in ms])]
            else:
                r += ['--', '--']
        rows.append(r)
    print('\nTab. R2  cost per run (one run at a time)')
    print('  %-28s %10s %8s %10s %8s' % ('method', 'time 1k s', 'MB', 'time 10k s', 'MB'))
    for r in rows:
        print('  %-28s %10s %8s %10s %8s' % tuple(r))
    tex = ['% Generated by smc/make_results_figures.py -- do not edit by hand.',
           '\\begin{tabular}{lrrrr}', '\\toprule',
           ' & \\multicolumn{2}{c}{$N = 1{,}000$} & \\multicolumn{2}{c}{$N = 10{,}000$} \\\\',
           '\\cmidrule(lr){2-3}\\cmidrule(lr){4-5}',
           'method & time (s) & memory (MB) & time (s) & memory (MB) \\\\', '\\midrule']
    tex += [' & '.join(r) + ' \\\\' for r in rows]
    tex += ['\\bottomrule', '\\end{tabular}', '']
    _write('results_cost.tex', '\n'.join(tex))


def main():
    names = taxon_names()
    mb = mrbayes()
    print('MrBayes: %d trees after burn-in; SS log Z %.2f' % (len(mb['lengths']), mb['ss']))
    smc = {m: smc_samples(m) for m, _, _ in METHODS}
    for m, label, _ in METHODS:
        print('  %-28s %d runs at N = %d' % (label, smc[m]['runs'], N_MAIN))
    fig_logz(mb)
    tab_logz(mb)
    tab_topologies(mb, smc, names)
    fig_splits(mb, smc, names)
    fig_tree_length(mb, smc)
    tab_cost()


if __name__ == '__main__':
    main()
