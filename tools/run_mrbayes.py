#!/usr/bin/env python3
"""Run MrBayes reference analyses for the datasets in experiments/datasets.yaml.

Two analyses per dataset, because they are not interchangeable:

  ss    stepping-stone -> the marginal likelihood (logZ) the SMC runs are
        compared against. Its posterior sample is NOT usable.
  mcmc  -> posterior tree samples and clade support.

The .nex files set `treeagepr=gamma((n-1)/10, sqrt(n-1)/10)`, which makes the
MrBayes tree-age prior match the `Exponential 10.` increments of the CorePPL models.

Without --experiment, the stepping-stone values are written to
experiments/references.yaml.
"""
import argparse
import json
import os
import re
import statistics
import subprocess
import sys
import time

import yaml

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TREEINF = os.path.join(REPO, 'coreppl', 'models', 'tree-inference')
MBDIR = os.path.join(TREEINF, 'smc', 'mrbayes')
RESULTS = os.path.join(TREEINF, 'smc', 'results', 'mrbayes')
EXPERIMENTS = os.path.join(REPO, 'experiments')

SS_RE = re.compile(
    r'Run\s+Marginal likelihood \(ln\)\s*\n\s*-+\s*\n\s*1\s+([-\d.]+)')


TIME_RE = re.compile(r'Analysis used ([\d.]+) seconds of CPU time')


def run_once(nex, seed, workdir, ngen=None):
    """Run mb on a copy of `nex` with the seed (and ngen) injected; -> (stdout, workdir)."""
    os.makedirs(workdir, exist_ok=True)
    dest = os.path.join(workdir, os.path.basename(nex))
    with open(nex) as fh:
        content = fh.read()
    if ngen is not None:
        content = re.sub(r'\bngen=\d+', 'ngen=%d' % ngen, content)
    content = content.replace('begin mrbayes;',
                              'begin mrbayes;\n    set seed=%d;' % seed)
    with open(dest, 'w') as fh:
        fh.write(content)
    # MrBayes caps file names at 99 characters and rejects longer ones outright,
    # and the results tree is deeper than that. Run it with cwd=workdir and hand
    # it the bare basename so the path it sees stays short; its outputs still
    # land next to the .nex, inside workdir.
    proc = subprocess.run(['mb', os.path.basename(dest)],
                          capture_output=True, text=True, cwd=workdir)
    with open(os.path.join(workdir, 'mb.log'), 'w') as fh:
        fh.write(proc.stdout)
        if proc.stderr:
            fh.write('\n--- stderr ---\n' + proc.stderr)
    return proc


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--datasets', nargs='+', help='default: all with a .nex present')
    ap.add_argument('--kind', choices=['ss', 'mcmc', 'both'], default='ss')
    ap.add_argument('--repeats', type=int, default=5,
                    help='SS repeats (MCMC always runs once; it has its own nruns)')
    ap.add_argument('--ngen', type=int, nargs='+',
                    help='override the .nex ngen; one study per value. Needs --experiment')
    ap.add_argument('--experiment',
                    help='write to smc/results/<experiment>/<dataset>/<kind>/ngen<N>/rep<i> '
                         'with a meta.json per rep, and leave references.yaml alone')
    ap.add_argument('--rerun', action='store_true')
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()
    if args.ngen and not args.experiment:
        ap.error('--ngen needs --experiment: a shortened run is not a reference')

    with open(os.path.join(EXPERIMENTS, 'datasets.yaml')) as fh:
        datasets = yaml.safe_load(fh)['datasets']
    names = args.datasets or [d['name'] for d in datasets]
    by_name = {d['name']: d for d in datasets}

    kinds = ['ss', 'mcmc'] if args.kind == 'both' else [args.kind]
    refs_path = os.path.join(EXPERIMENTS, 'references.yaml')
    refs = {}
    if os.path.exists(refs_path):
        with open(refs_path) as fh:
            refs = yaml.safe_load(fh) or {}

    for name in sorted(names, key=lambda n: by_name.get(n, {}).get('ntax', 0)):
        for kind, ngen in [(k, g) for k in kinds for g in (args.ngen or [None])]:
            stem = by_name[name].get('mrbayes_stem', name)
            nex = os.path.join(MBDIR, '%s_%s.nex' % (stem, kind))
            if not os.path.exists(nex):
                print('  %-14s %-4s no .nex, skipping' % (name, kind))
                continue
            if args.experiment:
                outdir = os.path.join(TREEINF, 'smc', 'results', args.experiment, name, kind,
                                      'ngen%d' % ngen if ngen else 'default')
            else:
                outdir = os.path.join(RESULTS, name, kind)
            marker = os.path.join(outdir, 'done')
            if os.path.exists(marker) and not args.rerun:
                print('  %-14s %-4s already done' % (name, kind))
                continue
            reps = args.repeats if kind == 'ss' else 1
            if args.dry_run:
                print('  %-14s %-4s would run %d rep(s)  (ntax=%d)'
                      % (name, kind, reps, by_name[name]['ntax']))
                continue

            values = []
            for i in range(1, reps + 1):
                work = os.path.join(outdir, 'rep%d' % i)
                t0 = time.time()
                proc = run_once(nex, seed=i * 1000 + 7, workdir=work, ngen=ngen)
                dt = time.time() - t0
                if args.experiment:
                    m = SS_RE.search(proc.stdout) if kind == 'ss' else None
                    c = TIME_RE.search(proc.stdout)
                    with open(os.path.join(work, 'meta.json'), 'w') as fh:
                        json.dump(dict(dataset=name, kind=kind, ngen=ngen, seed=i * 1000 + 7,
                                       logz=float(m.group(1)) if m else None, wall_s=round(dt, 3),
                                       cpu_s=float(c.group(1)) if c else None,
                                       status='ok' if proc.returncode == 0 else 'failed'),
                                  fh, indent=2)
                if proc.returncode != 0:
                    print('  %-14s %-4s rep%d FAILED (exit %d), see %s/mb.log'
                          % (name, kind, i, proc.returncode, work))
                    continue
                if kind == 'ss':
                    m = SS_RE.search(proc.stdout)
                    if not m:
                        print('  %-14s ss   rep%d: could not parse marginal '
                              'likelihood, see %s/mb.log' % (name, i, work))
                        continue
                    values.append(float(m.group(1)))
                    print('  %-14s ss   rep%d logZ=%.4f  (%.0fs)'
                          % (name, i, values[-1], dt))
                else:
                    print('  %-14s mcmc rep%d done (%.0fs)' % (name, i, dt))

            if args.experiment:
                if values:
                    print('  %-14s %-4s ngen=%s mean=%.4f sd=%.4f over %d reps'
                          % (name, kind, ngen, statistics.mean(values),
                             statistics.stdev(values) if len(values) > 1 else 0.0, len(values)))
                open(marker, 'w').close()
                continue
            entry = refs.setdefault(name, {})
            if kind == 'ss' and values:
                entry['ss_logz'] = round(statistics.mean(values), 4)
                entry['ss_logz_sd'] = (round(statistics.stdev(values), 4)
                                       if len(values) > 1 else 0.0)
                entry['ss_reps'] = len(values)
                print('  %-14s ss   mean=%.4f sd=%.4f over %d reps'
                      % (name, entry['ss_logz'], entry['ss_logz_sd'], len(values)))
            elif kind == 'mcmc':
                entry['mcmc_run'] = os.path.relpath(outdir, REPO)
            if values or kind == 'mcmc':
                open(marker, 'w').close()

    if not args.dry_run and not args.experiment:
        with open(refs_path, 'w') as fh:
            fh.write('# MrBayes reference values, written by tools/run_mrbayes.py.\n'
                     '# ss_logz is the stepping-stone marginal likelihood the SMC\n'
                     '# logZ estimates are compared against; posterior samples and\n'
                     '# clade support come from the mcmc run, never from ss.\n\n')
            yaml.safe_dump(refs, fh, default_flow_style=False, sort_keys=True)
        print('  references -> %s' % os.path.relpath(refs_path, REPO))
    return 0


if __name__ == '__main__':
    sys.exit(main())
