#!/usr/bin/env python3
"""(lookN, m) grid for the lookahead SMC, judged against MrBayes.

For every dataset, lookahead depth lookN and candidate count m, runs
coalescent-original-lookahead (distance-guided candidates, beta = 1) at each particle
count and seed, then writes an HTML page that answers two questions per setting:

  trees  does the SMC recover MrBayes' clades? MrBayes majority clades (pp > 0.5)
         recovered with SMC frequency > 0.5, the mean clade-frequency difference, and
         the topology distance, all against the MrBayes MCMC samples;
  log Z  does the estimate reach MrBayes' stepping-stone log Z, and does it get closer
         with more particles?

Usage, from the repository root:

  # run what is missing (resumable), then write the page
  python3 tools/lookahead_grid.py

  # re-render from the runs on disk, e.g. while a sweep is still going
  python3 tools/lookahead_grid.py --no-run

  # a smaller grid
  python3 tools/lookahead_grid.py --datasets primates --lookN 1 3 --m 1 2 --particles 1000

Defaults: dataset primates, lookN and m 1-5, 1,000 then
10,000 particles, seeds 1-5. Runs go to
coreppl/models/tree-inference/smc/results/<experiment>/<dataset>/L<lookN>-m<m>/N<N>/seed<s>/
(default experiment `lookahead-grid`), the page to lookahead-grid.html in that
directory. The per-particle steps.txt logs are deleted after each run unless
--keep-steps is given; the page needs only tl.txt and sp.txt.

References come from experiments/references.yaml (ss_logz) and the MrBayes MCMC tree
files found by tools/mrbayes_clades.py.
"""
import argparse
import collections
import concurrent.futures as cf
import copy
import html
import json
import math
import os
import re
import statistics
import sys
import threading
import time

TOOLS = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TOOLS)
import run_grid  # noqa: E402
import mrbayes_clades as MB  # noqa: E402
from runtime_tables import CSS as BASE_CSS, machine, git_state, fmt_time  # noqa: E402

MODEL = 'coalescent-original-lookahead'
MINUS = '−'
_lock = threading.Lock()


# ------------------------------------------------------------------------------ running

def run_dir(root, ds, L, m, N, s):
    return os.path.join(root, ds, 'L%d-m%d' % (L, m), 'N%d' % N, 'seed%d' % s)


def run_job(job, keep_steps):
    meta = run_grid.run_one(job)
    meta.update(lookN=job['lookN'], m=job['m'], cache=job['cache'], tail=job['tail'], ages=job['ages'],
                moves=job['moves'], topo=job['topo'])
    with open(os.path.join(job['outdir'], 'meta.json'), 'w') as fh:
        json.dump(meta, fh, indent=2)
    steps = os.path.join(job['outdir'], 'steps.txt')
    if not keep_steps and meta['status'] == 'ok' and os.path.exists(steps):
        os.remove(steps)
    return meta


def sweep(args, models_cfg, root):
    built = {}
    for ds in args.datasets:
        binary, sha = run_grid.compile_driver(MODEL, ds)
        built[ds] = (binary, sha)
        print('  built %s-%s %s' % (MODEL, ds, sha), flush=True)
    seeds = list(range(1, args.repeats + 1))
    os.makedirs(root, exist_ok=True)
    csv_path = os.path.join(root, 'runs.csv')
    walls = {}                       # (ds, L, m, N) -> [wall_s] of finished ok runs, for projections
    for N in args.particles:
        jobs, skipped = [], 0
        for ds in args.datasets:
            binary, sha = built[ds]
            for L in args.lookN:
                for m in args.m:
                    for s in seeds:
                        od = run_dir(root, ds, L, m, N, s)
                        prior = run_grid.read_meta(od)
                        if prior is not None and prior.get('binary_sha') == sha:
                            skipped += 1
                            if prior.get('status') == 'ok':
                                walls.setdefault((ds, L, m, N), []).append(prior['wall_s'])
                            continue
                        cfg = copy.deepcopy(models_cfg[MODEL])
                        cfg.setdefault('lookahead', {}).update(lookN=L, m=m, beta=1.0, cache=args.cache,
                                                               tail=args.tail, ages=args.ages,
                                                               moves=args.moves, topo=args.topo)
                        jobs.append(dict(dataset=ds, model=MODEL, model_cfg=cfg, particles=N, seed=s,
                                         binary=binary, sha=sha, outdir=od, timeout=args.timeout,
                                         serial=args.workers == 1, lookN=L, m=m, cache=args.cache,
                                         tail=args.tail, ages=args.ages, moves=args.moves,
                                         topo=args.topo))
        jobs.sort(key=lambda j: (j['lookN'] * j['m'], j['dataset'], j['seed']))
        if not jobs:
            print('  N=%d: nothing to run (%d already done)' % (N, skipped), flush=True)
            continue
        # a projection from the previous particle count, if there is one
        prev = [p for p in args.particles if p < N]
        if prev:
            p0 = max(prev)
            est = sum(statistics.median(walls[(j['dataset'], j['lookN'], j['m'], p0)]) * N / p0
                      for j in jobs if (j['dataset'], j['lookN'], j['m'], p0) in walls)
            print('  N=%d: %d runs, about %s of CPU from the N=%d times; at %d workers roughly %s of wall time '
                  '(parallel runs slow each other, so treat it as a lower bound)'
                  % (N, len(jobs), fmt_time(est), p0, args.workers, fmt_time(est / args.workers)), flush=True)
        print('  N=%d: %d run(s), %d already done, %d worker(s)' % (N, len(jobs), skipped, args.workers), flush=True)
        done = fails = 0
        t0 = time.time()
        with cf.ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = [pool.submit(run_job, j, args.keep_steps) for j in jobs]
            for fut in cf.as_completed(futures):
                meta = fut.result()
                done += 1
                fails += meta['status'] != 'ok'
                if meta['status'] == 'ok':
                    walls.setdefault((meta['dataset'], meta['lookN'], meta['m'], N), []).append(meta['wall_s'])
                run_grid.append_csv(csv_path, [meta])
                print('  [%d/%d %s] %-16s L%d m%d N=%d seed=%d logZ=%s %.1fs %s%s' % (
                    done, len(jobs), fmt_time(time.time() - t0), meta['dataset'], meta['lookN'], meta['m'], N,
                    meta['seed'], '%.2f' % meta['logz'] if meta['logz'] is not None else '--', meta['wall_s'],
                    'rss=%sMB' % meta['peak_rss_mb'] if meta.get('peak_rss_mb') else '',
                    '' if meta['status'] == 'ok' else ' <<< ' + meta['status']), flush=True)
        print('  N=%d: %d/%d ok' % (N, done - fails, done), flush=True)


# ------------------------------------------------------------------------------ analysis

def run_summary(od, ntax):
    """Clade and topology frequencies of one run, cached next to its outputs."""
    meta = run_grid.read_meta(od)
    cache = os.path.join(od, 'clades.json')
    if os.path.exists(cache):
        with open(cache) as fh:
            c = json.load(fh)
        if c.get('binary_sha') == meta.get('binary_sha'):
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
    out = dict(binary_sha=meta.get('binary_sha'),
               clades=[[sorted(c), p] for c, p in cf_.items()],
               topologies=[[[sorted(c) for c in sorted(t, key=lambda c: (len(c), sorted(c)))], p]
                           for t, p in tf.items() if p >= 1e-6])
    with open(cache, 'w') as fh:
        json.dump(out, fh)
    return out


def aggregate(runs, mb_clade, mb_topo, ss_logz, ss_sd):
    """Summary of one (dataset, lookN, m, N) over its finished runs."""
    ok = [r for r in runs if r['meta'].get('status') == 'ok']
    bad = sorted({r['meta'].get('status') for r in runs if r['meta'].get('status') != 'ok'})
    if not ok:
        return dict(n=0, bad=bad)
    lz = [r['meta']['logz'] for r in ok]
    mean = sum(lz) / len(lz)
    se = (statistics.stdev(lz) / math.sqrt(len(lz))) if len(lz) > 1 else float('nan')
    pooled, topo = collections.Counter(), collections.Counter()
    per_run_rec = []
    majority = [c for c, p in mb_clade.items() if p > 0.5]
    for r in ok:
        cf_ = {frozenset(c): p for c, p in r['clades']['clades']}
        for c, p in cf_.items():
            pooled[c] += p / len(ok)
        for t, p in r['clades']['topologies']:
            topo[frozenset(frozenset(c) for c in t)] += p / len(ok)
        per_run_rec.append(sum(cf_.get(c, 0) > 0.5 for c in majority))
    recovered = sum(pooled.get(c, 0) > 0.5 for c in majority)
    keys = [c for c in set(pooled) | set(mb_clade) if max(pooled.get(c, 0), mb_clade.get(c, 0)) >= 0.1]
    split_diff = sum(abs(pooled.get(c, 0) - mb_clade.get(c, 0)) for c in keys) / len(keys) if keys else 0.0
    tv = 0.5 * sum(abs(topo.get(t, 0) - mb_topo.get(t, 0)) for t in set(topo) | set(mb_topo))
    K = len(majority)
    if recovered == K and split_diff <= 0.05:
        trees = 'matches'
    elif recovered >= 0.8 * K:
        trees = 'close'
    elif recovered >= 1:
        trees = 'partial'
    else:
        trees = 'wrong'
    return dict(n=len(ok), bad=bad, mean=mean, se=se, gap=(mean - ss_logz) if ss_logz is not None else None,
                recovered=recovered, K=K, rec_lo=min(per_run_rec), rec_hi=max(per_run_rec), split_diff=split_diff,
                tv=tv, trees=trees, wall=statistics.median(r['meta']['wall_s'] for r in ok))


def logz_verdict(a_small, a_big):
    if not a_big or not a_big.get('n') or a_big.get('gap') is None:
        return None
    gap, se = abs(a_big['gap']), a_big['se']
    se = 0.0 if se != se else se
    if gap <= max(1.0, 2 * se):
        return 'reaches'
    if gap <= 3:
        return 'nearly'
    if a_small and a_small.get('n'):
        s0 = a_small['se'] if a_small['se'] == a_small['se'] else 0.0
        if a_big['mean'] - a_small['mean'] > 2 * math.hypot(s0, se):
            return 'improving'
    return 'stalled'


# ------------------------------------------------------------------------------ HTML

EXTRA_CSS = r'''
.v-matches { background: #CFE6D6; } .v-close { background: #E7F1E3; }
.v-partial { background: #F6EBD6; } .v-wrong { background: #F3D9D3; } .v-none { background: #FFFFFF; }
table.heat { width: auto; min-width: 0; border-collapse: separate; border-spacing: 3px; }
table.heat th, table.heat td { border: none; padding: 5px 8px; text-align: center; }
table.heat td.cell { min-width: 104px; border-radius: 4px; font: 400 12.5px/1.3 var(--f-mono); }
table.heat td.cell b { font-weight: 600; }
table.heat td.cell .k { display: block; color: var(--muted); font-size: 11.5px; }
table.heat th.rowh { text-align: right; color: var(--ink); }
.heats { display: flex; flex-wrap: wrap; gap: 12px 36px; }
.heats h3 { font: 600 15px/1.2 var(--f-sans); margin: 14px 0 4px; }
.pill { display: inline-block; padding: 1px 7px; border-radius: 3px; font: 500 12px/1.4 var(--f-sans); white-space: nowrap; }
.legend { display: flex; flex-wrap: wrap; gap: 6px 14px; font-size: 13px; color: var(--muted); margin: 6px 0; }
.legend span { display: inline-flex; align-items: center; gap: 6px; }
.legend i { width: 14px; height: 14px; border-radius: 3px; display: inline-block; border: 1px solid var(--rule); }
table.detail { min-width: 1100px; font-size: 13.5px; }
table.detail td, table.detail th { padding: 5px 10px 5px 0; }
table.detail th.grp { color: var(--ink); border-bottom: 2px solid var(--rule); text-align: left; }
.refs { font-size: 14px; }
'''

TREE_LABEL = {'matches': 'matches MrBayes', 'close': 'close', 'partial': 'partial', 'wrong': 'wrong tree'}


def fnum(v, d=1):
    return (MINUS if v < 0 else '') + '{:,.{d}f}'.format(abs(v), d=d)


def fgap(v):
    return (MINUS if v < 0 else '+') + '{:,.1f}'.format(abs(v))


def render(args, root, datasets_cfg):
    seeds = list(range(1, args.repeats + 1))
    sections, n_done, n_plan = [], 0, 0
    for ds in args.datasets:
        ntax = datasets_cfg[ds]['ntax']
        stem, ref = MB.reference(ds)
        ss, ss_sd = ref.get('ss_logz'), ref.get('ss_logz_sd')
        files = MB.mcmc_tree_files(ds)
        if files:
            mbsamples, mb_clade, mb_topo = MB.read_mcmc(files, MB.data_row_names(ds))
        else:
            mbsamples, mb_clade, mb_topo = [], {}, {}
        A = {}
        for L in args.lookN:
            for m in args.m:
                for N in args.particles:
                    runs = []
                    for s in seeds:
                        n_plan += 1
                        od = run_dir(root, ds, L, m, N, s)
                        meta = run_grid.read_meta(od)
                        if meta is None:
                            continue
                        n_done += 1
                        r = dict(meta=meta)
                        if meta.get('status') == 'ok':
                            r['clades'] = run_summary(od, ntax)
                        runs.append(r)
                    A[(L, m, N)] = aggregate(runs, mb_clade, mb_topo, ss, ss_sd) if runs else None
        # heatmaps
        heats = []
        for N in args.particles:
            rows = []
            for L in args.lookN:
                cells = []
                for m in args.m:
                    a = A[(L, m, N)]
                    if not a:
                        cells.append('<td class="cell v-none">…</td>')
                    elif not a['n']:
                        cells.append('<td class="cell v-wrong">%s</td>' % html.escape(', '.join(a['bad'])))
                    else:
                        small = [p for p in args.particles if p < N]
                        lzv = logz_verdict(A.get((L, m, max(small))) if small else None, a) if len(args.particles) > 1 and N == max(args.particles) else None
                        gap = fgap(a['gap']) if a['gap'] is not None else '—'
                        cells.append('<td class="cell v-%s" title="%s; log Z %s ± %s%s; %d runs"><b>%s</b>'
                                     '<span class="k">%d/%d clades</span></td>' % (
                                         a['trees'], TREE_LABEL[a['trees']], fnum(a['mean']), fnum(a['se'], 1) if a['se'] == a['se'] else '—',
                                         '; ' + lzv if lzv else '', a['n'], gap, a['recovered'], a['K']))
                rows.append('<tr><th class="rowh">lookN = %d</th>%s</tr>' % (L, ''.join(cells)))
            head = ''.join('<th>m = %d</th>' % m for m in args.m)
            heats.append('<div><h3>%s particles</h3><table class="heat"><thead><tr><th></th>%s</tr></thead><tbody>%s</tbody></table></div>'
                         % ('{:,}'.format(N), head, ''.join(rows)))
        # detail table
        trs = []
        for L in args.lookN:
            for m in args.m:
                cells = ['<td class="num">%d</td><td class="num">%d</td>' % (L, m)]
                for N in args.particles:
                    a = A[(L, m, N)]
                    if not a or not a['n']:
                        txt = '…' if not a else html.escape(', '.join(a['bad']))
                        cells.append('<td colspan="6" class="miss">%s</td>' % txt)
                        continue
                    cells.append('<td class="r num">%s <span class="sp">± %s · %d runs</span></td>' % (
                        fnum(a['mean']), fnum(a['se']) if a['se'] == a['se'] else '—', a['n']))
                    cells.append('<td class="r num">%s</td>' % (fgap(a['gap']) if a['gap'] is not None else '—'))
                    cells.append('<td class="r num">%d/%d <span class="sp">runs %d–%d</span></td>' % (a['recovered'], a['K'], a['rec_lo'], a['rec_hi']))
                    cells.append('<td class="r num">%.3f</td>' % a['split_diff'])
                    cells.append('<td class="r num">%.2f</td>' % a['tv'])
                    cells.append('<td><span class="pill v-%s">%s</span><span class="sp">%s</span></td>' % (
                        a['trees'], TREE_LABEL[a['trees']], fmt_time(a['wall']) + ' per run'))
                big = max(args.particles)
                if len(args.particles) > 1:
                    v = logz_verdict(A.get((L, m, min(args.particles))), A.get((L, m, big)))
                    cells.append('<td>%s</td>' % (html.escape(v) if v else '…'))
                trs.append('<tr>%s</tr>' % ''.join(cells))
        grp = ''.join('<th colspan="6" class="grp">%s particles</th>' % '{:,}'.format(N) for N in args.particles)
        sub = ''.join('<th class="r">log Z</th><th class="r">vs MrBayes</th><th class="r">majority clades</th>'
                      '<th class="r">clade freq. diff</th><th class="r">topology dist.</th><th>trees</th>' for _ in args.particles)
        lz_h = '<th>log Z with more particles</th>' if len(args.particles) > 1 else ''
        K = sum(p > 0.5 for p in mb_clade.values())
        top_pp = max(mb_topo.values()) if mb_topo else 0
        refs = ('<p class="refs">MrBayes stepping-stone log Z <b>%s</b>%s. MCMC: %s samples after 25%% burn-in from %d run file(s), '
                '%d distinct topologies (the most frequent has pp %.3f), %d majority clades (pp &gt; 0.5, root not counted).</p>'
                % (fnum(ss, 2) if ss is not None else 'not available', (' ± %.2f' % ss_sd) if ss_sd else '',
                   '{:,}'.format(len(mbsamples)), len(files), len(mb_topo), top_pp, K)) if files else \
               '<p class="refs">No MrBayes MCMC trees found for this dataset.</p>'
        d = datasets_cfg[ds]
        sections.append('''
<section>
  <h2>%s <span class="sp" style="display:inline">%s taxa · %s %s</span></h2>
  %s
  <p class="legend"><span><i class="v-matches"></i>matches MrBayes: every majority clade, clade frequencies within 0.05</span><span><i class="v-close"></i>close: ≥ 80%% of majority clades</span><span><i class="v-partial"></i>partial</span><span><i class="v-wrong"></i>wrong tree / failed</span></p>
  <p style="font-size:13.5px;color:var(--muted)">Each cell: log Z minus MrBayes (mean over seeds), then the majority clades recovered by the pooled SMC sample. Hover a cell for the mean ± standard error.</p>
  <div class="heats">%s</div>
  <div class="tablewrap"><table class="detail"><thead><tr><th colspan="2"></th>%s%s</tr><tr><th>lookN</th><th>m</th>%s%s</tr></thead><tbody>%s</tbody></table></div>
</section>''' % (html.escape(ds), d['ntax'], d['nchar'], 'patterns' if ds.endswith('_pat') else 'sites', refs,
                 ''.join(heats), grp, '<th></th>' if lz_h else '', sub, lz_h, ''.join(trs)))
    page = '''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lookahead Grid vs MrBayes</title>
<link rel="preconnect" href="https://fonts.googleapis.com"><link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=IBM+Plex+Mono:wght@400;500&family=IBM+Plex+Sans:wght@400;600&display=swap">
<style>%s%s</style></head><body><div class="wrap">
<header>
  <span class="meta">%s · commit %s · %d of %d runs done</span>
  <h1>Lookahead (lookN, m) against MrBayes</h1>
  <p>coalescent-original-lookahead with distance-chosen candidate pairs%s and β = 1, at %s particles, seeds %s. <b>lookN</b> is how many merges the prediction imagines; <b>m</b> is how many of the closest pairs it tries at each.</p>
</header>
%s
<ul class="notes">
  <li><b>Majority clades:</b> clades MrBayes puts above 0.5 posterior probability that the SMC sample also puts above 0.5, pooled over seeds (each run's particle weights normalised, runs weighted equally). “runs a–b” is the range for single runs.</li>
  <li><b>Clade freq. diff:</b> mean absolute difference between SMC and MrBayes clade frequencies, over clades at 0.1 or more in either. <b>Topology dist.:</b> total variation distance between the two topology distributions (0 = identical, 1 = no overlap).</li>
  <li><b>log Z with more particles</b> compares the largest particle count with the smallest: “reaches” is within 1 nat or two standard errors of MrBayes, “nearly” within 3, “improving” significantly closer than at the smaller count, “stalled” otherwise.</li>
  <li>A dataset ending in _pat is the compressed alignment; its output is byte-identical to the full one.</li>
</ul>
</div></body></html>''' % (BASE_CSS, EXTRA_CSS, html.escape(machine()), html.escape(git_state()), n_done, n_plan,
                            (', <b>ψ shared across particles</b> (cache = 1)' if args.cache else '')
                            + (', rollouts continued to the root with <b>tail = %d</b>' % args.tail
                               if args.tail else '')
                            + (', <b>data-scaled rollout ages</b> (ages = 1)' if args.ages else '')
                            + (', <b>%d node-slider moves</b> per step' % args.moves if args.moves else '')
                            + (', <b>%d topology moves</b> (NNI/SPR) per step' % args.topo if args.topo else ''),
                            ' and '.join('{:,}'.format(p) for p in args.particles), '1–%d' % args.repeats,
                            ''.join(sections))
    return page


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--experiment', default='lookahead-grid')
    ap.add_argument('--datasets', nargs='+', default=['primates'])
    ap.add_argument('--lookN', nargs='+', type=int, default=[1, 2, 3, 4, 5])
    ap.add_argument('--m', nargs='+', type=int, default=[1, 2, 3, 4, 5])
    ap.add_argument('--cache', type=int, choices=[0, 1], default=0,
                    help='1 = share psi across particles (binned age, ~4-8x faster); '
                         'use a separate --experiment per value')
    ap.add_argument('--ages', type=int, choices=[0, 1], default=0,
                    help='1 = rollout merge ages scaled to the data (JC distance); '
                         'use a separate --experiment per value')
    ap.add_argument('--moves', type=int, default=0,
                    help='K > 0: MrBayes-style node-slider moves per particle per step (needs --cache 0); '
                         'use a separate --experiment per value')
    ap.add_argument('--topo', type=int, default=0,
                    help='K > 0: MrBayes-style NNI/SPR topology moves per particle per step (needs --cache 0); '
                         'use a separate --experiment per value')
    ap.add_argument('--tail', type=int, default=0,
                    help='> 0: after the lookN window, roll on to the root scoring this many '
                         'candidates per merge (0 = off); use a separate --experiment per value')
    ap.add_argument('--particles', nargs='+', type=int, default=[1000, 10000])
    ap.add_argument('--repeats', type=int, default=5, help='seeds 1..N (default 5)')
    ap.add_argument('--workers', type=int, default=0, help='runs at a time (default: cores - 4, capped by memory)')
    ap.add_argument('--timeout', type=float, default=4 * 3600, help='per-run limit in seconds (default 4 h)')
    ap.add_argument('--keep-steps', action='store_true', help='keep the per-particle steps.txt logs')
    ap.add_argument('--no-run', action='store_true', help='only render from runs on disk')
    ap.add_argument('--html', help='output file (default: results/<experiment>/lookahead-grid.html)')
    args = ap.parse_args()
    args.particles = sorted(args.particles)

    datasets_cfg, models_cfg = run_grid.load_manifests()
    unknown = [d for d in args.datasets if d not in datasets_cfg]
    if unknown:
        ap.error('unknown dataset: %s' % ', '.join(unknown))
    if args.workers <= 0:
        args.workers = max(1, (os.cpu_count() or 8) - 4)
    root = os.path.join(run_grid.RESULTS, args.experiment)
    if not args.no_run:
        sweep(args, models_cfg, root)
    page = render(args, root, datasets_cfg)
    out = args.html or os.path.join(root, 'lookahead-grid.html')
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, 'w') as fh:
        fh.write(page)
    print('wrote', out)


if __name__ == '__main__':
    sys.exit(main())
