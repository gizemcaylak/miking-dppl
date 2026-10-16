#!/usr/bin/env python3
"""Summary table of a lookahead grid: (lookN, m) x dataset -> logZ and MrBayes topology recovery.

Reads the runs written by tools/lookahead_grid.py under
coreppl/models/tree-inference/smc/results/<experiment>/<dataset>/L<lookN>-m<m>/N<N>/seed<s>/
and writes one HTML page with a table per dataset. Per (lookN, m) it reports:

  log Z gap      mean log Z minus MrBayes' stepping-stone log Z (with SD and pooled over seeds)
  clades         MrBayes majority clades (pp > 0.5) that the pooled SMC sample also has above 0.5
  P(MB top)      SMC posterior probability of MrBayes' most probable topology
  P(MB 95%)      SMC probability mass on MrBayes' 95% credible set of topologies
  topology dist. total-variation distance between the two topology distributions (0 = same)
  time           mean wall time per run

It can be run while a grid is still going; unfinished settings are shown as '…'.

Usage, from the repository root:
  python3 tools/lookahead_table.py --experiment psi-root
  python3 tools/lookahead_table.py --experiment psi-root --lookN 1 3 99 --m 1 2 --out /tmp/t.html
"""
import argparse
import collections
import glob
import html
import json
import math
import os
import statistics
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TOOLS)
import run_grid  # noqa: E402
import mrbayes_clades as MB  # noqa: E402
import lookahead_grid as LG  # noqa: E402
from runtime_tables import machine, git_state  # noqa: E402

MINUS = '−'


def fnum(v, d=1, sign=False):
    s = ('%+.' + str(d) + 'f' if sign else '%.' + str(d) + 'f') % v
    return s.replace('-', MINUS)


def summarise(root, ds, L, m, N, ntax, majority, mb_topo, top_t, cred, ref):
    d = os.path.join(root, ds, 'L%d-m%d' % (L, m), 'N%d' % N)
    logz, walls, topo, clade = [], [], collections.Counter(), collections.Counter()
    for r in sorted(glob.glob(os.path.join(d, 'seed*'))):
        meta = run_grid.read_meta(r)
        if not meta or meta.get('status') != 'ok':
            continue
        logz.append(meta['logz']); walls.append(meta['wall_s'])
        c = LG.run_summary(r, ntax)
        for t, p in c['topologies']:
            topo[frozenset(frozenset(x) for x in t)] += p
        for cl, p in c['clades']:
            clade[frozenset(cl)] += p
    if not logz:
        return None
    k = len(logz)
    topo = {t: p / k for t, p in topo.items()}
    clade = {c: p / k for c, p in clade.items()}
    mx = max(logz)
    pooled = mx + math.log(sum(math.exp(x - mx) for x in logz) / k)
    return dict(
        runs=k, gap=statistics.mean(logz) - ref, sd=statistics.stdev(logz) if k > 1 else 0.0,
        pooled=pooled - ref, clades=sum(1 for c in majority if clade.get(c, 0) > 0.5),
        top=topo.get(top_t, 0.0), cred=sum(p for t, p in topo.items() if t in cred),
        tv=0.5 * sum(abs(topo.get(t, 0) - mb_topo.get(t, 0)) for t in set(topo) | set(mb_topo)),
        ntopo=sum(1 for p in topo.values() if p > 0.01),
        wall=statistics.mean(walls))


def cls_gap(g):
    return 'g' if g > -3 else ('w' if g > -30 else 'b')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--experiment', required=True)
    ap.add_argument('--datasets', nargs='+', default=['primates'])
    ap.add_argument('--lookN', nargs='+', type=int, default=[1, 2, 3, 5, 99])
    ap.add_argument('--m', nargs='+', type=int, default=[1, 2, 3])
    ap.add_argument('--particles', type=int, default=10000)
    ap.add_argument('--title', default='Lookahead to the root: log Z and MrBayes topologies')
    ap.add_argument('--out', help='output file (default: results/<experiment>/lookahead-table.html)')
    args = ap.parse_args()

    datasets_cfg, _ = run_grid.load_manifests()
    root = os.path.join(run_grid.RESULTS, args.experiment)
    sections = []
    for ds in args.datasets:
        stem, ref = MB.reference(ds)
        ss = ref.get('ss_logz')
        files = MB.mcmc_tree_files(ds)
        if ss is None or not files:
            print('  skip %s: no MrBayes reference' % ds)
            continue
        _, mb_clade, mb_topo = MB.read_mcmc(files, MB.data_row_names(ds))
        majority = [c for c, p in mb_clade.items() if p > 0.5]
        ranked = sorted(mb_topo.items(), key=lambda x: -x[1])
        top_t, top_p = ranked[0]
        cred, acc = set(), 0.0
        for t, p in ranked:
            cred.add(t); acc += p
            if acc >= 0.95:
                break
        ntax = datasets_cfg[ds].get('ntax') or len(MB.data_row_names(ds) or [])
        body = []
        # With the one-candidate completion (tail = 1) every rollout reaches the root and lookN only
        # sets how many imagined merges score m candidates; with m = 1 all lookN are the same rollout,
        # so m = 1 is shown once.
        ms_multi = [m for m in args.m if m > 1]
        if 1 in args.m:
            r = summarise(root, ds, max(args.lookN), 1, args.particles, ntax, majority, mb_topo, top_t, cred, ss)
            if r is None:
                r = next((x for x in (summarise(root, ds, L, 1, args.particles, ntax, majority, mb_topo, top_t,
                                                cred, ss) for L in args.lookN) if x), None)
            if r is None:
                body.append('<tr><th class="l">1 candidate all the way</th><td>1</td><td colspan="9" class="note">…</td></tr>')
            else:
                body.append(
                    '<tr><th class="l">1 candidate all the way</th><td>1</td><td class="%s">%s</td><td>%s</td><td>%s</td>'
                    '<td>%d</td><td>%d / %d</td><td>%.2f</td><td>%.2f</td><td>%.2f</td><td>%s</td></tr>' % (
                        cls_gap(r['gap']), fnum(r['gap'], sign=True), fnum(r['sd']), fnum(r['pooled'], sign=True),
                        r['ntopo'], r['clades'], len(majority), r['top'], r['cred'], r['tv'], LG.fmt_time(r['wall'])))
        for L in args.lookN:
            for i, m in enumerate(ms_multi):
                r = summarise(root, ds, L, m, args.particles, ntax, majority, mb_topo, top_t, cred, ss)
                lab = 'all (to root)' if L >= 99 else '%d, then 1 candidate' % L
                first = '<th class="l" rowspan="%d">%s</th>' % (len(ms_multi), lab) if i == 0 else ''
                if r is None:
                    body.append('<tr>%s<td>%d</td><td colspan="9" class="note">…</td></tr>' % (first, m))
                    continue
                body.append(
                    '<tr>%s<td>%d</td><td class="%s">%s</td><td>%s</td><td>%s</td><td>%d</td><td>%d / %d</td>'
                    '<td>%.2f</td><td>%.2f</td><td>%.2f</td><td>%s</td></tr>' % (
                        first, m, cls_gap(r['gap']), fnum(r['gap'], sign=True), fnum(r['sd']),
                        fnum(r['pooled'], sign=True), r['ntopo'], r['clades'], len(majority), r['top'], r['cred'],
                        r['tv'], LG.fmt_time(r['wall']) if hasattr(LG, 'fmt_time') else '%.0f s' % r['wall']))
        sections.append('''
<h2>%s <span class="note">%s taxa</span></h2>
<p class="note">MrBayes: stepping-stone log Z %s; %d majority clades; most probable topology pp %.3f; 95%% credible set = %d topologies; %d topologies above 1%%.</p>
<div class="wrap"><table>
<tr><th class="l">careful steps (m candidates)</th><th>m</th><th>log Z gap</th><th>SD</th><th>pooled gap</th><th>SMC topologies (&gt;1%%)</th><th>MrBayes clades</th><th>P(MrBayes top)</th><th>P(MrBayes 95%% set)</th><th>topology dist.</th><th>time / run</th></tr>
%s
</table></div>''' % (html.escape(ds), ntax, fnum(ss, 2), len(majority), top_p, len(cred),
                      sum(1 for p in mb_topo.values() if p > 0.01), '\n'.join(body)))

    page = '''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lookahead Root Table</title>
<style>
:root{--bg:#fbfaf7;--fg:#1f2328;--muted:#5d646d;--card:#ffffff;--line:#e3e0d8;--good:#1f7a4d;--warn:#9a6700;--bad:#b3261e;--goodbg:#e6f4ec;--warnbg:#fff4d6;--badbg:#fbe9e7}
@media (prefers-color-scheme:dark){:root:not([data-theme="light"]){--bg:#15171a;--fg:#e6e6e6;--muted:#9aa1a9;--card:#1d2024;--line:#30343a;--good:#6fcf97;--warn:#e3b341;--bad:#f28b82;--goodbg:#173325;--warnbg:#3a3014;--badbg:#3a1c1a}}
:root[data-theme="dark"]{--bg:#15171a;--fg:#e6e6e6;--muted:#9aa1a9;--card:#1d2024;--line:#30343a;--good:#6fcf97;--warn:#e3b341;--bad:#f28b82;--goodbg:#173325;--warnbg:#3a3014;--badbg:#3a1c1a}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--fg);font:16px/1.6 system-ui,-apple-system,"Segoe UI",sans-serif}
main{max-width:960px;margin:0 auto;padding:32px 16px 64px}
h1{font-size:1.6rem;margin:0 0 4px} h2{font-size:1.2rem;margin:28px 0 4px}
.wrap{overflow-x:auto}
table{border-collapse:collapse;font-variant-numeric:tabular-nums;font-size:.92rem;min-width:100%%}
th,td{border:1px solid var(--line);padding:5px 9px;text-align:right;white-space:nowrap}
th{background:var(--card)} .l{text-align:left}
.g{background:var(--goodbg);color:var(--good);font-weight:600}
.w{background:var(--warnbg);color:var(--warn)}
.b{background:var(--badbg);color:var(--bad)}
.note{color:var(--muted);font-size:.9rem}
ul{padding-left:20px}
</style></head><body><main>
<h1>%s</h1>
<p class="note">%s · %s · experiment <code>%s</code> · %s particles, seeds pooled.</p>
<p>Every rollout (imagined continuation) runs to the root. The first <b>lookN</b> imagined merges each score the <b>m</b> closest candidate pairs (the “careful steps”); the remaining ones to the root score one candidate each. “All (to root)” uses m candidates throughout. With m = 1 there are no careful steps, so it is shown once. ψ is shared across particles (cache = 1) and imagined merges use data-scaled ages (ages = 1).</p>
%s
<ul class="note">
<li><b>log Z gap</b>: mean log Z minus MrBayes (green &gt; −3, amber &gt; −30, red otherwise); <b>pooled</b>: log of the mean Z over seeds.</li>
<li><b>SMC topologies (&gt;1%%)</b>: distinct tree topologies the pooled SMC sample puts more than 1%% probability on (compare with MrBayes' count above). 1 means the sampler has collapsed onto a single tree. The count is pooled over the seeds: when each run collapses onto its own few trees (data27), different seeds add different trees, so a higher count there does not mean a better spread within a run.</li>
<li><b>MrBayes clades</b>: majority clades (pp &gt; 0.5) that the pooled SMC sample also has above 0.5. A single wrong tree can still share most clades with MrBayes' trees.</li>
<li><b>P(MrBayes top)</b>: SMC probability of MrBayes' most probable topology (compare with its MrBayes pp above). <b>P(MrBayes 95%% set)</b>: SMC mass on the topologies in MrBayes' 95%% credible set.</li>
<li><b>topology dist.</b>: total-variation distance between the SMC and MrBayes topology distributions (0 = identical, 1 = no overlap).</li>

</ul>
</main></body></html>''' % (html.escape(args.title), html.escape(machine()), html.escape(git_state()),
                            html.escape(args.experiment), '{:,}'.format(args.particles), ''.join(sections))
    out = args.out or os.path.join(root, 'lookahead-table.html')
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, 'w') as fh:
        fh.write(page)
    print('wrote', out)


if __name__ == '__main__':
    sys.exit(main())
