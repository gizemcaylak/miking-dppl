#!/usr/bin/env python3
"""Collect grid results into one tidy table for the figure scripts.

Figure scripts currently walk raw result directories and re-parse filename
conventions (tl_{p}_{r}.txt, primates_lookahead_n{n}_b{beta}{suffix}.npz, ...).
This reads the per-run meta.json files that run_grid.py writes -- rebuilding
runs.csv from the tree if it is missing or stale -- and emits one row per run,
plus an optional per-configuration summary with the MrBayes reference attached.
"""
import argparse
import csv
import json
import os
import statistics
import sys

import yaml

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TREEINF = os.path.join(REPO, 'coreppl', 'models', 'tree-inference')
RESULTS = os.path.join(TREEINF, 'smc', 'results')
EXPERIMENTS = os.path.join(REPO, 'experiments')

FIELDS = ['dataset', 'model', 'particles', 'seed', 'logz', 'wall_s',
          'peak_rss_mb', 'binary_sha', 'status']


def scan(root):
    """Every meta.json under `root`, newest layout only."""
    rows = []
    for dirpath, _, files in os.walk(root):
        if 'meta.json' not in files:
            continue
        try:
            with open(os.path.join(dirpath, 'meta.json')) as fh:
                rows.append(json.load(fh))
        except (OSError, ValueError) as exc:
            print('  unreadable %s: %s' % (dirpath, exc), file=sys.stderr)
    rows.sort(key=lambda r: (r.get('dataset', ''), r.get('model', ''),
                             r.get('particles', 0), r.get('seed', 0)))
    return rows


def references():
    path = os.path.join(EXPERIMENTS, 'references.yaml')
    if not os.path.exists(path):
        return {}
    with open(path) as fh:
        return yaml.safe_load(fh) or {}


def summarize(rows, refs):
    """Group by (dataset, model, particles); logZ mean/sd and gap to MrBayes."""
    groups = {}
    for r in rows:
        if r.get('status') != 'ok' or r.get('logz') is None:
            continue
        groups.setdefault((r['dataset'], r['model'], r['particles']), []).append(r)
    out = []
    for (ds, model, p), rs in sorted(groups.items()):
        z = [r['logz'] for r in rs]
        walls = [r['wall_s'] for r in rs if r.get('wall_s') is not None]
        rss = [r['peak_rss_mb'] for r in rs if r.get('peak_rss_mb')]
        ref = (refs.get(ds) or {}).get('ss_logz')
        out.append(dict(
            dataset=ds, model=model, particles=p, runs=len(rs),
            logz_mean=round(statistics.mean(z), 4),
            logz_sd=round(statistics.stdev(z), 4) if len(z) > 1 else 0.0,
            logz_min=round(min(z), 4), logz_max=round(max(z), 4),
            wall_s_mean=round(statistics.mean(walls), 1) if walls else None,
            peak_rss_mb_max=round(max(rss), 1) if rss else None,
            mrbayes_ss_logz=ref,
            gap_to_mrbayes=round(statistics.mean(z) - ref, 4) if ref is not None else None))
    return out


def write_csv(path, rows, fields):
    if not rows:
        return
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', newline='') as fh:
        w = csv.DictWriter(fh, fieldnames=fields, extrasaction='ignore')
        w.writeheader()
        w.writerows(rows)


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--experiment', default='grid')
    ap.add_argument('--summary', action='store_true',
                    help='also write summary.csv and print it')
    args = ap.parse_args()

    root = os.path.join(RESULTS, args.experiment)
    if not os.path.isdir(root):
        print('no results at %s' % root, file=sys.stderr)
        return 1
    rows = scan(root)
    write_csv(os.path.join(root, 'runs.csv'), rows, FIELDS)
    print('  %d run(s) -> %s' % (len(rows), os.path.relpath(
        os.path.join(root, 'runs.csv'), REPO)))

    bad = [r for r in rows if r.get('status') != 'ok']
    if bad:
        print('  %d run(s) not ok:' % len(bad))
        for r in bad[:10]:
            print('    %s/%s N=%s seed=%s -> %s'
                  % (r.get('dataset'), r.get('model'), r.get('particles'),
                     r.get('seed'), r.get('status')))

    if args.summary:
        summary = summarize(rows, references())
        fields = ['dataset', 'model', 'particles', 'runs', 'logz_mean', 'logz_sd',
                  'logz_min', 'logz_max', 'wall_s_mean', 'peak_rss_mb_max',
                  'mrbayes_ss_logz', 'gap_to_mrbayes']
        write_csv(os.path.join(root, 'summary.csv'), summary, fields)
        print('  %d configuration(s) -> summary.csv\n' % len(summary))
        hdr = ('%-13s %-30s %7s %5s %13s %8s %8s %9s'
               % ('dataset', 'model', 'N', 'runs', 'logZ mean', 'sd', 'wall_s', 'rss_mb'))
        print('  ' + hdr)
        print('  ' + '-' * len(hdr))
        for s in summary:
            print('  %-13s %-30s %7d %5d %13.4f %8.4f %8s %9s'
                  % (s['dataset'], s['model'], s['particles'], s['runs'],
                     s['logz_mean'], s['logz_sd'],
                     s['wall_s_mean'] if s['wall_s_mean'] is not None else '-',
                     s['peak_rss_mb_max'] if s['peak_rss_mb_max'] is not None else '-'))
    return 0


if __name__ == '__main__':
    sys.exit(main())
