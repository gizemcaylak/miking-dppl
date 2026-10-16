#!/usr/bin/env python3
"""One page comparing every SMC method we have run, per dataset, at 10k particles.

Each row is one method (an experiment directory plus a (lookN, m) setting written by
tools/lookahead_grid.py). Columns, identical for every row:

  log Z gap      mean log Z minus MrBayes' stepping-stone log Z, SD over seeds, pooled over seeds
  clades         MrBayes majority clades that the pooled SMC sample also has above 0.5
  P(MB top)      SMC probability of MrBayes' most probable topology
  P(MB 95%)      SMC mass on MrBayes' 95% credible set of topologies
  topology dist. total-variation distance to MrBayes' topology distribution (0 = identical)
  time           mean wall time per run

The best value per column and dataset is highlighted. Re-run any time: settings whose runs are
missing are shown as '…', so the page fills in as experiments finish.

Usage, from the repository root:
  python3 tools/method_comparison.py [--out FILE]
"""
import argparse
import html
import os
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TOOLS)
import run_grid  # noqa: E402
import mrbayes_clades as MB  # noqa: E402
import lookahead_grid as LG  # noqa: E402
from lookahead_table import summarise, fnum  # noqa: E402
from runtime_tables import machine, git_state  # noqa: E402

N = 10000
DATASETS = ['primates']

# (group, label, settings, experiment, lookN, m[, particles]) -- particles defaults to N
METHODS = [
    ('No lookahead', 'plain SMC', 'lookN=0', 'nolook-k0', 0, 1),
    ('No lookahead', 'plain SMC + 1 slider move', 'moves=1', 'nolook-k1', 0, 1),
    ('No lookahead', 'plain SMC + 3 slider moves', 'moves=3', 'nolook-k3', 0, 1),
    ('No lookahead', 'plain SMC + 10 slider moves', 'moves=10', 'nolook-k10', 0, 1),

    ('Lookahead, fixed rollout ages', 'lookN=1, m=1', 'ages=0', 'lookahead-grid', 1, 1),
    ('Lookahead, fixed rollout ages', 'lookN=3, m=1', 'ages=0', 'lookahead-grid', 3, 1),
    ('Lookahead, fixed rollout ages', 'lookN=3, m=2', 'ages=0', 'lookahead-grid', 3, 2),
    ('Lookahead, fixed rollout ages', 'lookN=3, m=3', 'ages=0', 'lookahead-grid', 3, 3),
    ('Lookahead, fixed rollout ages', 'lookN=5, m=1', 'ages=0', 'lookahead-grid', 5, 1),
    ('Lookahead, fixed rollout ages', 'to the root, m=1', 'ages=0, cache=1', 'psi-fullhorizon', 99, 1),
    ('Lookahead, fixed rollout ages', 'to the root, m=2', 'ages=0, cache=1', 'psi-fullhorizon', 99, 2),
    ('Lookahead, fixed rollout ages', '1 careful step (m=2), then 1 candidate', 'ages=0, cache=1, tail=1', 'psi-hybrid', 1, 2),
    ('Lookahead, fixed rollout ages', '3 careful steps (m=2), then 1 candidate', 'ages=0, cache=1, tail=1', 'psi-hybrid', 3, 2),

    ('Lookahead, data-scaled rollout ages', 'lookN=3, m=1 (window only)', 'ages=1, cache=1', 'psi-ages', 3, 1),
    ('Lookahead, data-scaled rollout ages', 'lookN=3, m=2 (window only)', 'ages=1, cache=1', 'psi-ages', 3, 2),
    ('Lookahead, data-scaled rollout ages', 'to the root, m=1', 'ages=1, cache=1', 'psi-root', 99, 1),
    ('Lookahead, data-scaled rollout ages', '1 careful step (m=3), then 1 candidate', 'ages=1, cache=1, tail=1', 'psi-root', 1, 3),
    ('Lookahead, data-scaled rollout ages', '2 careful steps (m=2), then 1 candidate', 'ages=1, cache=1, tail=1', 'psi-root', 2, 2),
    ('Lookahead, data-scaled rollout ages', '2 careful steps (m=3), then 1 candidate', 'ages=1, cache=1, tail=1', 'psi-root', 2, 3),
    ('Lookahead, data-scaled rollout ages', '3 careful steps (m=2), then 1 candidate', 'ages=1, cache=1, tail=1', 'psi-root', 3, 2),
    ('Lookahead, data-scaled rollout ages', 'to the root, m=2', 'ages=1, cache=1', 'psi-root', 99, 2),

    ('Lookahead + node slider', 'lookN=3, m=2 + 1 slider move', 'ages=0, cache=0', 'slide-k1', 3, 2),
    ('Lookahead + node slider', 'lookN=3, m=2 + 3 slider moves', 'ages=0, cache=0', 'slide-k3', 3, 2),
    ('Lookahead + node slider', 'to the root, m=1 (uncached, no moves)', 'ages=1, cache=0', 'slide-root-k0', 99, 1),
    ('Lookahead + node slider', 'to the root, m=1 + 1 slider move', 'ages=1, cache=0', 'slide-root-k1', 99, 1),

    ('Topology moves (MrBayes-style NNI/SPR)', 'plain SMC + 1 topology move', 'lookN=0, topo=1', 'topo-nolook-k1', 0, 1),
    ('Topology moves (MrBayes-style NNI/SPR)', 'plain SMC + 3 topology moves', 'lookN=0, topo=3', 'topo-nolook-k3', 0, 1),
    ('Topology moves (MrBayes-style NNI/SPR)', 'plain SMC + 10 topology moves', 'lookN=0, topo=10', 'topo-nolook-k10', 0, 1),
    ('Topology moves (MrBayes-style NNI/SPR)', 'lookN=3, m=2 + 1 topology move', 'ages=0, cache=0, topo=1', 'topo-l3m2-k1', 3, 2),
    ('Topology moves (MrBayes-style NNI/SPR)', 'to the root, m=1 + 1 topology move', 'ages=1, cache=0, topo=1', 'topo-root-k1', 99, 1),
    ('Topology moves (MrBayes-style NNI/SPR)', 'to the root, m=1 + 3 topology moves', 'ages=1, cache=0, topo=3', 'topo-root-k3', 99, 1),
]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--out', help='default: results/method-comparison.html')
    args = ap.parse_args()
    datasets_cfg, _ = run_grid.load_manifests()
    sections = []
    for ds in DATASETS:
        _, ref = MB.reference(ds)
        ss = ref['ss_logz']
        _, mb_clade, mb_topo = MB.read_mcmc(MB.mcmc_tree_files(ds), MB.data_row_names(ds))
        majority = [c for c, p in mb_clade.items() if p > 0.5]
        ranked = sorted(mb_topo.items(), key=lambda x: -x[1])
        top_t, top_p = ranked[0]
        cred, acc = set(), 0.0
        for t, p in ranked:
            cred.add(t); acc += p
            if acc >= 0.95:
                break
        ntax = datasets_cfg[ds].get('ntax')
        rows = []
        for row in METHODS:
            grp, label, settings, exp, L, m = row[:6]
            npart = row[6] if len(row) > 6 else N
            root = os.path.join(run_grid.RESULTS, exp)
            r = summarise(root, ds, L, m, npart, ntax, majority, mb_topo, top_t, cred, ss) \
                if os.path.isdir(os.path.join(root, ds)) else None
            rows.append((grp, label, settings, exp, r))
        done = [r for *_, r in rows if r]
        best = {}
        if done:
            best = dict(gap=max(r['gap'] for r in done), clades=max(r['clades'] for r in done),
                        top=min(abs(r['top'] - top_p) for r in done), cred=max(r['cred'] for r in done),
                        tv=min(r['tv'] for r in done))
        body, last = [], None
        for grp, label, settings, exp, r in rows:
            if grp != last:
                body.append('<tr class="grp"><th colspan="11" class="l">%s</th></tr>' % html.escape(grp))
                last = grp
            name = '<td class="l">%s<br><span class="note">%s · <code>%s</code></span></td>' % (
                html.escape(label), html.escape(settings), html.escape(exp))
            if r is None:
                body.append('<tr>%s<td colspan="9" class="note">…</td></tr>' % name)
                continue
            hl = lambda cond: ' class="best"' if cond else ''
            gcls = 'g' if r['gap'] > -3 else ('w' if r['gap'] > -30 else 'b')
            body.append(
                '<tr>%s<td class="%s%s">%s</td><td>%s</td><td>%s</td><td>%d</td><td%s>%d / %d</td><td%s>%.2f</td>'
                '<td%s>%.2f</td><td%s>%.2f</td><td>%s</td></tr>' % (
                    name, gcls, ' best' if r['gap'] == best['gap'] else '', fnum(r['gap'], sign=True),
                    fnum(r['sd']), fnum(r['pooled'], sign=True), r['ntopo'],
                    hl(r['clades'] == best['clades']), r['clades'], len(majority),
                    hl(abs(r['top'] - top_p) == best['top']), r['top'],
                    hl(r['cred'] == best['cred']), r['cred'], hl(r['tv'] == best['tv']), r['tv'],
                    LG.fmt_time(r['wall'])))
        sections.append('''
<h2>%s <span class="note">%s taxa · MrBayes log Z %s · %d majority clades · top topology pp %.3f · 95%% set = %d topologies · %d topologies above 1%%</span></h2>
<div class="wrap"><table>
<tr><th class="l">method</th><th>log Z gap</th><th>SD</th><th>pooled</th><th>SMC topologies (&gt;1%%)</th><th>MrBayes clades</th><th>P(MrBayes top)</th><th>P(95%% set)</th><th>topology dist.</th><th>time / run</th></tr>
%s
</table></div>''' % (html.escape(ds), ntax, fnum(ss, 2), len(majority), top_p, len(cred),
                      sum(1 for p in mb_topo.values() if p > 0.01), '\n'.join(body)))

    page = '''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>SMC Method Comparison</title>
<style>
:root{--bg:#fbfaf7;--fg:#1f2328;--muted:#5d646d;--card:#ffffff;--line:#e3e0d8;--good:#1f7a4d;--warn:#9a6700;--bad:#b3261e;--goodbg:#e6f4ec;--warnbg:#fff4d6;--badbg:#fbe9e7;--grp:#eef2f7;--ring:#2f5d8a}
@media (prefers-color-scheme:dark){:root:not([data-theme="light"]){--bg:#15171a;--fg:#e6e6e6;--muted:#9aa1a9;--card:#1d2024;--line:#30343a;--good:#6fcf97;--warn:#e3b341;--bad:#f28b82;--goodbg:#173325;--warnbg:#3a3014;--badbg:#3a1c1a;--grp:#22282f;--ring:#7fb0e0}}
:root[data-theme="dark"]{--bg:#15171a;--fg:#e6e6e6;--muted:#9aa1a9;--card:#1d2024;--line:#30343a;--good:#6fcf97;--warn:#e3b341;--bad:#f28b82;--goodbg:#173325;--warnbg:#3a3014;--badbg:#3a1c1a;--grp:#22282f;--ring:#7fb0e0}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--fg);font:15px/1.5 system-ui,-apple-system,"Segoe UI",sans-serif}
main{max-width:1100px;margin:0 auto;padding:28px 16px 64px}
h1{font-size:1.6rem;margin:0 0 4px} h2{font-size:1.15rem;margin:28px 0 6px}
.wrap{overflow-x:auto}
table{border-collapse:collapse;font-variant-numeric:tabular-nums;font-size:.9rem;min-width:100%%}
th,td{border:1px solid var(--line);padding:4px 8px;text-align:right;white-space:nowrap;vertical-align:top}
th{background:var(--card)} .l{text-align:left;white-space:normal}
tr.grp th{background:var(--grp);font-size:.85rem;text-transform:uppercase;letter-spacing:.04em}
.g{background:var(--goodbg);color:var(--good);font-weight:600}
.w{background:var(--warnbg);color:var(--warn)}
.b{background:var(--badbg);color:var(--bad)}
.best{outline:2px solid var(--ring);outline-offset:-2px;font-weight:700}
.note{color:var(--muted);font-size:.82rem}
code{font:.85em ui-monospace,SFMono-Regular,Menlo,monospace}
ul{padding-left:20px}
</style></head><body><main>
<h1>SMC methods compared against MrBayes</h1>
<p class="note">%s · %s · 10,000 particles unless the row says otherwise, 5 seeds per method, seeds pooled for the tree columns.</p>
%s
<ul class="note">
<li><b>log Z gap</b>: mean log Z minus MrBayes (green &gt; −3, amber &gt; −30, red otherwise); <b>pooled</b>: log of the mean Z over seeds. A framed cell is the best value in that column for that dataset (for P(MrBayes top): the closest to MrBayes' own pp).</li>
<li><b>SMC topologies (&gt;1%%)</b>: distinct tree topologies the pooled SMC sample puts more than 1%% probability on (MrBayes' own count is in the heading); 1 means the sampler collapsed onto a single tree. The count is pooled over the seeds: when each run collapses onto its own few trees (data27), different seeds add different trees, so a higher count there does not mean a better spread within a run. <b>MrBayes clades</b>: majority clades (pp &gt; 0.5) that the pooled SMC sample also has above 0.5; a single wrong tree can still share most clades with MrBayes' trees. <b>P(MrBayes top)</b>: SMC probability of MrBayes' most probable topology. <b>P(95%% set)</b>: SMC mass on MrBayes' 95%% credible topologies. <b>topology dist.</b>: total-variation distance (0 = identical, 1 = no overlap).</li>
<li><b>Settings:</b> m = candidate pairs per imagined merge; lookN = imagined merges scored with m candidates (“careful steps”); tail = then one candidate per merge to the root; ages = 1: imagined merges use data-scaled ages; cache = 1: ψ shared across particles; slider moves: MrBayes-style node-age moves after each resampling (needs cache = 0).</li>
<li>Times are per run under a shared machine load and are only roughly comparable across experiments.</li>
</ul>
</main></body></html>''' % (html.escape(machine()), html.escape(git_state()), ''.join(sections))
    out = args.out or os.path.join(run_grid.RESULTS, 'method-comparison.html')
    with open(out, 'w') as fh:
        fh.write(page)
    print('wrote', out)


if __name__ == '__main__':
    sys.exit(main())
