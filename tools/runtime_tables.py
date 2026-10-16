#!/usr/bin/env python3
"""Runtime tables: how long each SMC method takes per dataset at a few particle counts.

Runs the (dataset x method x particles x seed) grid with tools/run_grid.py, then writes
an HTML page with one row per dataset and method: median wall-clock time at each particle
count (with the spread over seeds), the marginal cost per particle, the slowdown against
plain coalescent-original, and peak memory.

Usage, from the repository root:

  # run what is missing (resumable) and write the page
  python3 tools/runtime_tables.py

  # only re-render from the runs already on disk
  python3 tools/runtime_tables.py --no-run

  # a smaller grid
  python3 tools/runtime_tables.py --datasets primates --particles 1 10

Defaults: every dataset with `generate: true` in experiments/datasets.yaml (compressed
_pat datasets get their own rows), the four methods below with the settings in
experiments/models.yaml, 1 / 10 / 100 particles, seeds 1-3, 8 runs at a time.
Results go to coreppl/models/tree-inference/smc/results/<experiment>/ (default
`runtime`) and the page to runtime.html in the same directory.

A time is the wall clock of one run of the compiled driver: process start, reading the
data, inference and writing tl/sp/steps. Compilation is not included. Runs made by an
older build of a driver (a different source hash) are ignored, so a changed model never
mixes old and new numbers.
"""
import argparse
import datetime
import html
import json
import os
import platform
import statistics
import subprocess
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TOOLS)
import run_grid  # noqa: E402

METHODS = [
    ('coalescent-original', 'Plain SMC', 'uniform random pair, no lookahead'),
    ('coalescent-original-dist', 'Distance pairs', 'distance-guided pair proposal, no lookahead'),
    ('coalescent-original-lookahead', 'Lookahead', 'uniform pair; prediction scores the closest candidate pairs'),
    ('coalescent-original-lookahead-distpair', 'Lookahead + distance pairs',
     'distance-guided pair proposal plus the lookahead prediction'),
]
MINUS = '−'


# ------------------------------------------------------------------------------ data

def settings_text(cfg):
    la = cfg.get('lookahead')
    if not la:
        return ''
    keys = [('lookN', 'lookN'), ('m', 'm'), ('beta', 'β'), ('eps', 'eps'), ('kShape', 'kShape'), ('rjTopo', 'rjTopo')]
    return ', '.join('%s = %s' % (label, la[k]) for k, label in keys if k in la)


def load_runs(root, datasets, methods):
    """{(dataset, model, particles): [meta, ...]} for runs made by the current driver source."""
    runs, stale = {}, 0
    for ds in datasets:
        for model in methods:
            driver = os.path.join(run_grid.BENCH, '%s-%s.dppl' % (model, ds))
            if not os.path.exists(driver):
                continue
            sha = run_grid.source_sha(driver)
            base = os.path.join(root, ds, model)
            if not os.path.isdir(base):
                continue
            for ndir in os.listdir(base):
                if not ndir.startswith('N'):
                    continue
                for sdir in os.listdir(os.path.join(base, ndir)):
                    meta = run_grid.read_meta(os.path.join(base, ndir, sdir))
                    if meta is None:
                        continue
                    if meta.get('binary_sha') != sha:
                        stale += 1
                        continue
                    runs.setdefault((ds, model, meta['particles']), []).append(meta)
    return runs, stale


def summary(metas):
    """(median s, min s, max s, peak MB, n ok, statuses of failed runs) or None."""
    if not metas:
        return None
    ok = [m for m in metas if m.get('status') == 'ok']
    bad = sorted({m.get('status') for m in metas if m.get('status') != 'ok'})
    if not ok:
        return dict(ok=0, bad=bad)
    t = [m['wall_s'] for m in ok]
    rss = [m['peak_rss_mb'] for m in ok if m.get('peak_rss_mb')]
    return dict(ok=len(ok), bad=bad, med=statistics.median(t), lo=min(t), hi=max(t),
                rss=max(rss) if rss else None)


# ------------------------------------------------------------------------------ formatting

def fmt_time(s):
    if s is None:
        return '—'
    if s < 1:
        return '%.2f s' % s
    if s < 10:
        return '%.1f s' % s
    if s < 120:
        return '%.0f s' % s
    if s < 3600:
        return '%.1f min' % (s / 60)
    return '%.1f h' % (s / 3600)


def fmt_per_particle(s):
    if s is None:
        return '—'
    if s < 0.0005:
        return '&lt; 1 ms'
    if s < 1:
        return '%.0f ms' % (s * 1000) if s >= 0.01 else '%.1f ms' % (s * 1000)
    return '%.1f s' % s


def fmt_mem(mb):
    if mb is None:
        return '—'
    return '%.0f MB' % mb if mb < 1024 else '%.1f GB' % (mb / 1024)


def machine():
    cpu = platform.processor() or ''
    try:
        with open('/proc/cpuinfo') as fh:
            for line in fh:
                if line.startswith('model name'):
                    cpu = line.split(':', 1)[1].strip()
                    break
    except OSError:
        pass
    return '%s, %d cores' % (cpu or 'unknown CPU', os.cpu_count() or 0)


def git_state():
    try:
        sha = subprocess.run(['git', 'rev-parse', '--short', 'HEAD'], cwd=run_grid.REPO,
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, universal_newlines=True).stdout.strip()
        dirty = subprocess.run(['git', 'status', '--porcelain', '--untracked-files=no'], cwd=run_grid.REPO,
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, universal_newlines=True).stdout.strip()
        return sha + (' with uncommitted changes' if dirty else '')
    except OSError:
        return 'unknown'


CSS = r'''
:root {
  color-scheme: light;
  --paper: #FFFFFF; --surface: #FFFFFF; --ink: #1B1F1C; --muted: #69716B; --rule: #E2E6E1;
  --hi: #F3F6F2; --accent: #2F6B4F; --accent-tint: #E6F1EA; --warn: #A2521B;
  --heat-0: #FFFFFF; --heat-1: #F1F7F2; --heat-2: #E2EFE5; --heat-3: #CDE4D4; --heat-4: #B3D5BE; --heat-5: #94C3A4;
  --f-sans: "IBM Plex Sans", "Helvetica Neue", Arial, sans-serif;
  --f-mono: "IBM Plex Mono", ui-monospace, Menlo, Consolas, monospace;
}
* { box-sizing: border-box; }
body { margin: 0; background: var(--paper); color: var(--ink); font: 400 15px/1.5 var(--f-sans);
       padding-inline: 20px; padding-block: 32px 72px; }
.wrap { max-width: 1240px; margin-inline: auto; }
.meta { font: 500 12.5px/1.4 var(--f-mono); color: var(--muted); letter-spacing: 0.02em; }
h1 { font: 600 32px/1.15 var(--f-sans); margin: 8px 0 6px; letter-spacing: -0.01em; }
h2 { font: 600 20px/1.2 var(--f-sans); margin: 40px 0 8px; }
p { margin: 0 0 10px; max-width: 760px; }
.num { font-family: var(--f-mono); font-variant-numeric: tabular-nums; }
.methods { display: grid; grid-template-columns: repeat(auto-fit, minmax(250px, 1fr)); gap: 10px 20px; margin: 14px 0 6px; padding: 0; list-style: none; }
.methods li { border-top: 2px solid var(--rule); padding-top: 6px; font-size: 14px; }
.methods b { display: block; font-weight: 600; }
.methods code { font: 400 12.5px var(--f-mono); color: var(--muted); }
.tablewrap { overflow-x: auto; margin: 10px 0 6px; }
table { border-collapse: collapse; width: 100%; font-size: 14px; }
th, td { padding: 6px 12px 6px 0; border-bottom: 1px solid var(--rule); text-align: left; vertical-align: baseline; }
th { font: 600 11.5px/1.25 var(--f-sans); letter-spacing: 0.04em; text-transform: uppercase; color: var(--muted); vertical-align: bottom; }
td.r, th.r { text-align: right; }
td .sp { display: block; font: 400 11.5px var(--f-mono); color: var(--muted); }
tr.group td { padding-top: 16px; border-bottom: 2px solid var(--rule); font-weight: 600; }
tr.group td .dim { font-weight: 400; color: var(--muted); }
td.miss { color: var(--muted); }
td.bad { color: var(--warn); font-weight: 600; }
table.overview { min-width: 760px; }
table.overview td.cell { text-align: right; font-family: var(--f-mono); font-variant-numeric: tabular-nums; }
table.full { min-width: 980px; }
.h0 { background: var(--heat-0); } .h1 { background: var(--heat-1); } .h2 { background: var(--heat-2); }
.h3 { background: var(--heat-3); } .h4 { background: var(--heat-4); } .h5 { background: var(--heat-5); }
.notes { font-size: 13.5px; color: var(--muted); max-width: 900px; padding-left: 18px; }
.notes li { margin: 4px 0; }
'''


def heat_class(s, lo, hi):
    """Log-scale shade between the fastest and slowest cell of the overview."""
    import math
    if s is None or lo is None or hi is None or hi <= lo:
        return 'h0'
    x = (math.log10(s) - math.log10(lo)) / (math.log10(hi) - math.log10(lo))
    return 'h%d' % min(5, max(0, int(x * 5.999)))


def render(datasets_cfg, models_cfg, names, methods, particles, runs, stale, experiment, workers, repeats):
    def label(ds):
        d = datasets_cfg[ds]
        if ds.endswith('_pat'):
            base = datasets_cfg.get(ds[:-4], {})
            return '%s taxa · %s patterns of %s sites' % (d['ntax'], d['nchar'], base.get('nchar', '?'))
        return '%s taxa · %s sites' % (d['ntax'], d['nchar'])

    def has_driver(ds, m):
        return os.path.exists(os.path.join(run_grid.BENCH, '%s-%s.dppl' % (m, ds)))

    S = {(ds, m, p): summary(runs.get((ds, m, p))) for ds in names for m in methods for p in particles}
    top = max(particles)

    # overview: median at the largest particle count
    vals = [S[(ds, m, top)]['med'] for ds in names for m in methods
            if S[(ds, m, top)] and S[(ds, m, top)].get('ok')]
    lo, hi = (min(vals), max(vals)) if vals else (None, None)
    ov_rows = []
    for ds in names:
        cells = []
        for m in methods:
            s = S[(ds, m, top)]
            if not has_driver(ds, m):
                cells.append('<td class="cell miss" title="no driver for this dataset">—</td>')
            elif s is None:
                cells.append('<td class="cell miss" title="not run yet">…</td>')
            elif not s.get('ok'):
                cells.append('<td class="cell bad">%s</td>' % html.escape(', '.join(s['bad'])))
            else:
                cells.append('<td class="cell %s">%s</td>' % (heat_class(s['med'], lo, hi), fmt_time(s['med'])))
        ov_rows.append('<tr><td><b>%s</b><span class="sp">%s</span></td>%s</tr>' % (html.escape(ds), label(ds), ''.join(cells)))
    ov_head = ''.join('<th class="r">%s</th>' % html.escape(dict((a, b) for a, b, _ in METHODS).get(m, m)) for m in methods)

    # full table
    full_rows = []
    for ds in names:
        base = ds[:-4] if ds.endswith('_pat') else ds
        full_rows.append('<tr class="group"><td colspan="%d">%s <span class="dim">%s</span></td></tr>'
                         % (4 + len(particles), html.escape(ds), label(ds)))
        plain = S.get((base, 'coalescent-original', top))
        for m in methods:
            if not has_driver(ds, m):
                continue
            cells = []
            for p in particles:
                s = S[(ds, m, p)]
                if s is None:
                    cells.append('<td class="r miss">…</td>')
                elif not s.get('ok'):
                    cells.append('<td class="r bad">%s</td>' % html.escape(', '.join(s['bad'])))
                else:
                    spread = '' if s['ok'] < 2 else '<span class="sp">%s–%s</span>' % (fmt_time(s['lo']), fmt_time(s['hi']))
                    cells.append('<td class="r num">%s%s</td>' % (fmt_time(s['med']), spread))
            # marginal cost per particle from the two largest particle counts
            per = None
            ps = sorted(particles)
            if len(ps) >= 2:
                a, b = S[(ds, m, ps[-2])], S[(ds, m, ps[-1])]
                if a and b and a.get('ok') and b.get('ok'):
                    per = (b['med'] - a['med']) / (ps[-1] - ps[-2])
            st = S[(ds, m, top)]
            rel = '—'
            if st and st.get('ok') and plain and plain.get('ok') and plain['med'] > 0:
                rel = '×%s' % ('%.1f' % (st['med'] / plain['med']) if st['med'] / plain['med'] < 10 else '%.0f' % (st['med'] / plain['med']))
                if ds != base:
                    rel += ' †'
            mem = fmt_mem(st['rss']) if st and st.get('ok') else '—'
            name = dict((a, b) for a, b, _ in METHODS).get(m, m)
            full_rows.append('<tr><td>%s<span class="sp">%s</span></td>%s<td class="r num">%s</td><td class="r num">%s</td><td class="r num">%s</td></tr>'
                             % (html.escape(name), html.escape(settings_text(models_cfg[m]) or m), ''.join(cells),
                                fmt_per_particle(per), rel, mem))
    p_head = ''.join('<th class="r">%s particle%s</th>' % ('{:,}'.format(p), '' if p == 1 else 's') for p in particles)

    method_items = ''.join('<li><b>%s</b>%s<br><code>%s%s</code></li>' % (
        html.escape(b), html.escape(c), html.escape(a),
        (' · ' + html.escape(settings_text(models_cfg[a]))) if settings_text(models_cfg[a]) else '')
        for a, b, c in METHODS if a in methods)
    n_runs = sum(len(v) for v in runs.values())
    newest = max((os.path.getmtime(os.path.join(run_grid.RESULTS, experiment, k[0], k[1], 'N%d' % k[2]))
                  for k in runs), default=None)
    when = datetime.datetime.fromtimestamp(newest).strftime('%Y-%m-%d %H:%M') if newest else '—'
    ps = sorted(particles)
    per_note = ('from the medians at %s and %s particles: (t%s − t%s) / %s' % (ps[-2], ps[-1], ps[-1], ps[-2], ps[-1] - ps[-2])
                if len(ps) >= 2 else 'needs at least two particle counts')

    return '''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>SMC Runtime Tables</title>
<link rel="preconnect" href="https://fonts.googleapis.com"><link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=IBM+Plex+Mono:wght@400;500&family=IBM+Plex+Sans:wght@400;600&display=swap">
<style>%s</style></head><body><div class="wrap">
<header>
  <span class="meta">%s · commit %s · %d runs · newest %s</span>
  <h1>SMC runtime by dataset</h1>
  <p>Median wall-clock time of one run, over seeds %s, run %d at a time. A run is the compiled driver end to end: start-up, reading the data, inference and writing the output files. Compilation is not included.</p>
</header>
<ul class="methods">%s</ul>
<section>
  <h2>Overview at %s particles</h2>
  <p>Shading is on a log scale from the fastest to the slowest cell. A dash means that method has no driver for the dataset.</p>
  <div class="tablewrap"><table class="overview"><thead><tr><th>dataset</th>%s</tr></thead><tbody>%s</tbody></table></div>
</section>
<section>
  <h2>All particle counts</h2>
  <div class="tablewrap"><table class="full"><thead><tr><th>method</th>%s<th class="r">per extra particle</th><th class="r">vs plain SMC at %s</th><th class="r">peak memory at %s</th></tr></thead><tbody>%s</tbody></table></div>
  <ul class="notes">
    <li>Small grey numbers under a time are the fastest and slowest of the seeds.</li>
    <li>Per extra particle: %s. It removes the fixed start-up cost that dominates small runs.</li>
    <li>vs plain SMC: time at %s particles divided by coalescent-original on the same data. † On compressed <code>_pat</code> rows the comparison is against coalescent-original on the uncompressed alignment, which has no compressed driver.</li>
    <li>“…” means not run yet%s.</li>
  </ul>
</section>
</div></body></html>''' % (
        CSS, html.escape(machine()), html.escape(git_state()), n_runs, when,
        ', '.join(map(str, range(1, repeats + 1))) if repeats else 'on disk', workers, method_items,
        '{:,}'.format(top), ov_head, ''.join(ov_rows),
        p_head, '{:,}'.format(top), '{:,}'.format(top), ''.join(full_rows),
        per_note, '{:,}'.format(top),
        '; %d older runs from a previous build were ignored' % stale if stale else '')


# ------------------------------------------------------------------------------ main

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--experiment', default='runtime', help='results subdirectory (default: runtime)')
    ap.add_argument('--datasets', nargs='+', help='dataset names (default: every generated dataset)')
    ap.add_argument('--methods', nargs='+', default=[m for m, _, _ in METHODS], help='model names from experiments/models.yaml')
    ap.add_argument('--particles', nargs='+', type=int, default=[1, 10, 100])
    ap.add_argument('--repeats', type=int, default=3, help='seeds 1..N per configuration (default 3)')
    ap.add_argument('--workers', type=int, default=8, help='runs at a time (default 8; 1 = serial)')
    ap.add_argument('--timeout', type=float, default=3600, help='per-run limit in seconds (default 3600)')
    ap.add_argument('--no-run', action='store_true', help='only render from runs already on disk')
    ap.add_argument('--html', help='output file (default: results/<experiment>/runtime.html)')
    args = ap.parse_args()

    datasets_cfg, models_cfg = run_grid.load_manifests()
    unknown = [m for m in args.methods if m not in models_cfg]
    if unknown:
        ap.error('unknown method: %s' % ', '.join(unknown))
    names = args.datasets or [n for n, d in datasets_cfg.items() if d.get('generate')]
    unknown = [n for n in names if n not in datasets_cfg]
    if unknown:
        ap.error('unknown dataset: %s' % ', '.join(unknown))
    # smallest first; a compressed dataset right after its uncompressed one
    names.sort(key=lambda n: (datasets_cfg[n]['ntax'],
                              datasets_cfg.get(n[:-4] if n.endswith('_pat') else n, datasets_cfg[n])['nchar'],
                              n.replace('_pat', ''), n.endswith('_pat')))

    if not args.no_run:
        cmd = [sys.executable, os.path.join(TOOLS, 'run_grid.py'), '--experiment', args.experiment,
               '--datasets'] + names + ['--models'] + args.methods + \
              ['--particles'] + [str(p) for p in args.particles] + \
              ['--repeats', str(args.repeats), '--workers', str(args.workers), '--timeout', str(args.timeout)]
        print('running:', ' '.join(cmd[1:]), flush=True)
        rc = subprocess.run(cmd, cwd=run_grid.REPO).returncode
        if rc != 0:
            print('run_grid.py reported failed runs; they are shown on the page', flush=True)

    root = os.path.join(run_grid.RESULTS, args.experiment)
    runs, stale = load_runs(root, names, args.methods)
    page = render(datasets_cfg, models_cfg, names, args.methods, args.particles, runs, stale,
                  args.experiment, args.workers, args.repeats)
    out = args.html or os.path.join(root, 'runtime.html')
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, 'w') as fh:
        fh.write(page)
    print('wrote %s (%d runs)' % (out, sum(len(v) for v in runs.values())))
    return 0


if __name__ == '__main__':
    sys.exit(main())
