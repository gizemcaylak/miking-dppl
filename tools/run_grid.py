#!/usr/bin/env python3
"""Compile and run a (dataset x model x particles x seed) grid of SMC benchmarks.

  * binaries are content-hashed (driver + transitive includes), so a changed
    source is always recompiled;
  * every run sets PPL_SEED, so a run is reproducible;
  * the worker pool is sized by peak RSS as well as core count;
  * runs are resumable: a run whose meta.json exists is skipped;
  * every run gets OCAMLRUNPARAM=GC_PARAMS unless the caller sets its own; with
    OCaml's default GC the lookahead models spend a large share of their time in
    major collections. Outputs are bit-identical either way.

logZ is read from the first line of the tl file, which is where
helper/postProcess.dppl writes distEmpiricalNormConst. It is not on stdout.

Layout:
  smc/results/<experiment>/<dataset>/<model>/N<particles>/seed<s>/{tl,sp,steps}.txt
  smc/results/<experiment>/runs.csv
"""
import argparse
import concurrent.futures as cf
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import threading
import time

import yaml

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_benchmarks  # noqa: E402

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TREEINF = os.path.join(REPO, 'coreppl', 'models', 'tree-inference')
BENCH = os.path.join(TREEINF, 'smc', 'benchmarks')
RESULTS = os.path.join(TREEINF, 'smc', 'results')
BINDIR = os.path.join(REPO, 'build', 'bench')
EXPERIMENTS = os.path.join(REPO, 'experiments')

GC_PARAMS = 's=8M,o=200'   # minor heap 8M words, major-heap space overhead 200%
GNU_TIME = '/usr/bin/time' if os.path.exists('/usr/bin/time') else None

CSV_FIELDS = ['dataset', 'model', 'particles', 'seed', 'logz', 'wall_s',
              'peak_rss_mb', 'binary_sha', 'stdin', 'status']
_csv_lock = threading.Lock()


# ---------------------------------------------------------------- compilation

INCLUDE_RE = re.compile(r'^include\s+"([^"]+)"', re.M)


def transitive_includes(path, seen=None):
    """Repo-local includes reachable from `path` (stdlib includes are ignored)."""
    seen = seen if seen is not None else set()
    path = os.path.normpath(path)
    if path in seen or not os.path.exists(path):
        return seen
    seen.add(path)
    base = os.path.dirname(path)
    for inc in INCLUDE_RE.findall(open(path).read()):
        cand = os.path.normpath(os.path.join(base, inc))
        if os.path.exists(cand):
            transitive_includes(cand, seen)
    return seen


def source_sha(driver):
    h = hashlib.sha256()
    for path in sorted(transitive_includes(driver)):
        h.update(path.encode())
        with open(path, 'rb') as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def compile_driver(model, dataset, force=False):
    """-> (binary path, sha). Compiles only if that exact source is not built."""
    driver = os.path.join(BENCH, '%s-%s.dppl' % (model, dataset))
    if not os.path.exists(driver):
        raise FileNotFoundError(driver)
    sha = source_sha(driver)
    os.makedirs(BINDIR, exist_ok=True)
    binary = os.path.join(BINDIR, '%s-%s-%s' % (model, dataset, sha))
    if os.path.exists(binary) and not force:
        return binary, sha
    libs = 'coreppl=%s' % os.path.join(REPO, 'coreppl', 'src')
    if os.environ.get('MCORE_LIBS'):
        libs = os.environ['MCORE_LIBS'] + ':' + libs
    env = dict(os.environ, MCORE_LIBS=libs)
    proc = subprocess.run(['cppl', driver, '--output', binary],
                          capture_output=True, text=True, env=env)
    if proc.returncode != 0:
        raise RuntimeError('compiling %s failed:\n%s' % (os.path.basename(driver),
                                                         proc.stderr.strip()))
    return binary, sha


# ----------------------------------------------------------------- single run

def stdin_line(model_cfg, particles, paths):
    """Build the colon-separated line the driver reads from stdin."""
    la = model_cfg.get('lookahead', {})
    files = (paths['steps'], paths['tl'], paths['sp'])
    if model_cfg.get('template') == 'coalescent-original-lookahead':
        return '%d:%d:%s:%d:%d:%d:%d:%s:%s:%s\n' % ((
            particles, la['lookN'], la['beta'], la['m'],
            la['cache'], la['ages'], la['exh']) + files)
    if model_cfg.get('template') == 'coalescent-original-lookahead-distpair':
        return '%d:%d:%s:%d:%s:%d:%d:%d:%s:%s:%s\n' % ((
            particles, la['lookN'], la['beta'], la['m'], la['eps'],
            la['cache'], la['ages'], la['exh']) + files)
    return '%d:%s:%s\n' % (particles, paths['tl'], paths['sp'])


def read_meta(outdir):
    path = os.path.join(outdir, 'meta.json')
    if not os.path.exists(path):
        return None
    try:
        with open(path) as fh:
            return json.load(fh)
    except (OSError, ValueError):
        return None


def read_logz(tl_path):
    try:
        with open(tl_path) as fh:
            for line in fh:
                line = line.strip()
                if line:
                    return float(line)
    except (OSError, ValueError):
        pass
    return None


def run_one(job):
    outdir = job['outdir']
    os.makedirs(outdir, exist_ok=True)
    paths = {k: os.path.join(outdir, '%s.txt' % k) for k in ('tl', 'sp', 'steps')}
    line = stdin_line(job['model_cfg'], job['particles'], paths)

    # /usr/bin/time reports the peak RSS of *that* child, which is what we need:
    # resource.getrusage(RUSAGE_CHILDREN).ru_maxrss is a high-water mark across
    # every child this process has ever reaped, so once one big run has happened
    # the delta for later runs is 0, and it is meaningless under parallelism.
    cmd = [GNU_TIME, '-f', '%M', job['binary']] if GNU_TIME else [job['binary']]
    t0 = time.time()
    timed_out = False
    try:
        proc = subprocess.run(cmd, input=line, capture_output=True, text=True,
                              env=dict({'OCAMLRUNPARAM': GC_PARAMS}, **os.environ,
                                       PPL_SEED=str(job['seed'])),
                              timeout=job.get('timeout') or None)
    except subprocess.TimeoutExpired as exc:
        timed_out = True
        proc = subprocess.CompletedProcess(cmd, returncode=-1, stdout='',
                                           stderr=(exc.stderr or b'').decode('utf-8', 'replace')
                                           if isinstance(exc.stderr, bytes) else (exc.stderr or ''))
    wall = time.time() - t0
    rss_mb = None
    stderr = proc.stderr
    if GNU_TIME and proc.returncode == 0:
        head, _, tail = stderr.rstrip('\n').rpartition('\n')
        peak = tail.strip()
        if peak.isdigit():
            rss_mb = int(peak) / 1024.0
            stderr = head

    logz = read_logz(paths['tl'])
    status = 'ok'
    if timed_out:
        status = 'timeout'
    elif proc.returncode != 0:
        status = 'exit%d' % proc.returncode
    elif logz is None:
        status = 'no-logz'
    elif logz != logz or logz in (float('inf'), float('-inf')):
        status = 'nonfinite-logz'

    meta = dict(dataset=job['dataset'], model=job['model'], particles=job['particles'],
                seed=job['seed'], logz=logz, wall_s=round(wall, 3),
                peak_rss_mb=round(rss_mb, 1) if rss_mb else None,
                binary_sha=job['sha'], stdin=line.strip(), status=status)
    if status != 'ok':
        meta['stderr'] = stderr.strip()[:2000]
    with open(os.path.join(outdir, 'meta.json'), 'w') as fh:
        json.dump(meta, fh, indent=2)
    return meta


# ----------------------------------------------------------------- the driver

def load_manifests():
    with open(os.path.join(EXPERIMENTS, 'datasets.yaml')) as fh:
        datasets = {d['name']: d for d in yaml.safe_load(fh)['datasets']}
    with open(os.path.join(EXPERIMENTS, 'models.yaml')) as fh:
        models = {m['name']: m for m in yaml.safe_load(fh)['models']}
    return datasets, models


def append_csv(path, rows):
    new = not os.path.exists(path)
    with _csv_lock, open(path, 'a', newline='') as fh:
        w = csv.DictWriter(fh, fieldnames=CSV_FIELDS, extrasaction='ignore')
        if new:
            w.writeheader()
        for r in rows:
            w.writerow(r)


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--experiment', default='grid', help='results subdirectory name')
    ap.add_argument('--datasets', nargs='+', help='dataset names (default: all generated)')
    ap.add_argument('--models', nargs='+', required=True)
    ap.add_argument('--particles', nargs='+', type=int, default=[1000])
    ap.add_argument('--seeds', nargs='+', type=int, default=[1])
    ap.add_argument('--repeats', type=int, help='use seeds 1..N instead of --seeds')
    ap.add_argument('--workers', type=int, default=0,
                    help='0 = auto from --mem-budget-gb and measured RSS; 1 = serial')
    ap.add_argument('--mem-budget-gb', type=float, default=0.0,
                    help='0 = 80%% of total RAM')
    ap.add_argument('--rss-estimate-mb', type=float, default=0.0,
                    help='expected peak RSS per run; sizes the pool')
    ap.add_argument('--compile-only', action='store_true')
    ap.add_argument('--force-compile', action='store_true')
    ap.add_argument('--rerun', action='store_true', help='ignore existing meta.json')
    ap.add_argument('--timeout', type=float, default=0,
                    help='per-run wall-clock limit in seconds (0 = none). A run that '
                         'exceeds it is recorded as status=timeout and the sweep '
                         'continues, so one pathological configuration cannot stall '
                         'a calibration pass.')
    ap.add_argument('--dry-run', action='store_true')
    ap.add_argument('--set', nargs='+', default=[], metavar='KEY=VALUE',
                    help='override lookahead settings from models.yaml for this '
                         'sweep, e.g. --set eps=0 (an ablation). Use a separate '
                         '--experiment so the results do not mix with the defaults.')
    args = ap.parse_args()

    datasets, models = load_manifests()
    if args.set:
        def _num(v):
            try:
                return int(v)
            except ValueError:
                return float(v)
        over = dict((kv.split('=', 1)[0], _num(kv.split('=', 1)[1])) for kv in args.set)
        for m in args.models:
            if m in models and 'lookahead' in models[m]:
                bad = set(over) - set(models[m]['lookahead'])
                if bad:
                    ap.error('%s has no setting %s' % (m, ', '.join(sorted(bad))))
                cfg = dict(models[m])
                cfg['lookahead'] = dict(cfg.get('lookahead', {}), **over)
                models[m] = cfg
        print('  lookahead overrides: %s' % over)
    names = args.datasets or list(datasets)
    unknown = [n for n in names if n not in datasets] + \
              [m for m in args.models if m not in models]
    if unknown:
        ap.error('unknown dataset/model: %s' % ', '.join(unknown))
    # smallest first, so a grid that has to be interrupted got the cheap runs done
    names.sort(key=lambda n: (datasets[n]['ntax'], datasets[n]['nchar']))
    seeds = list(range(1, args.repeats + 1)) if args.repeats else args.seeds

    # ---- compile
    gen_benchmarks.generate(verbose=False)
    built = {}
    for ds in names:
        for m in args.models:
            try:
                binary, sha = compile_driver(m, ds, force=args.force_compile)
            except FileNotFoundError:
                print('  no driver for %s-%s, skipping' % (m, ds))
                continue
            except RuntimeError as exc:
                print('  COMPILE FAIL %s-%s\n%s' % (m, ds, exc))
                continue
            built[(ds, m)] = (binary, sha)
            print('  built %-32s %s' % ('%s-%s' % (m, ds), sha))
    if args.compile_only:
        print('  %d binaries ready in %s' % (len(built), BINDIR))
        return 0

    # ---- plan
    root = os.path.join(RESULTS, args.experiment)
    jobs, skipped, stale = [], 0, 0
    for (ds, m), (binary, sha) in sorted(built.items()):
        for p in args.particles:
            for s in seeds:
                outdir = os.path.join(root, ds, m, 'N%d' % p, 'seed%d' % s)
                prior = read_meta(outdir)
                if prior is not None and not args.rerun:
                    # Resume only onto a result produced by *this* source. The
                    # binary is content-hashed, so a changed model or driver
                    # gives a different sha and the run is redone rather than
                    # silently mixing pre- and post-change numbers in one sweep.
                    if prior.get('binary_sha') == sha:
                        skipped += 1
                        continue
                    stale += 1
                jobs.append(dict(dataset=ds, model=m, model_cfg=models[m], particles=p,
                                 seed=s, binary=binary, sha=sha, outdir=outdir,
                                 timeout=args.timeout, serial=False))
    # order cheap-first so calibration numbers arrive early
    jobs.sort(key=lambda j: (datasets[j['dataset']]['ntax'], j['particles']))

    if args.dry_run:
        for j in jobs:
            print('  would run %s/%s N=%d seed=%d' % (j['dataset'], j['model'],
                                                      j['particles'], j['seed']))
        print('  %d to run, %d already done%s'
              % (len(jobs), skipped,
                 ', %d stale (source changed)' % stale if stale else ''))
        return 0
    if not jobs:
        print('  nothing to run (%d already done)' % skipped)
        return 0

    # ---- size the pool by memory, not just cores
    workers = args.workers
    if workers <= 0:
        budget_gb = args.mem_budget_gb or (total_ram_gb() * 0.8)
        if args.rss_estimate_mb > 0:
            workers = max(1, int(budget_gb * 1024 / args.rss_estimate_mb))
        else:
            workers = os.cpu_count() or 1
        workers = min(workers, os.cpu_count() or 1, len(jobs))
    serial = workers == 1
    for j in jobs:
        j['serial'] = serial
    print('  %d run(s), %d already done%s, %d worker(s)'
          % (len(jobs), skipped,
             ', %d stale (source changed, redoing)' % stale if stale else '',
             workers))

    os.makedirs(root, exist_ok=True)
    csv_path = os.path.join(root, 'runs.csv')
    done = fails = 0
    if serial:
        for j in jobs:
            meta = run_one(j)
            done += 1
            fails += meta['status'] != 'ok'
            report(meta, done, len(jobs))
            append_csv(csv_path, [meta])
    else:
        # as_completed, not map: map yields in submission order, so one slow job
        # would hide the progress of everything finishing behind it.
        with cf.ThreadPoolExecutor(max_workers=workers) as pool:
            futures = [pool.submit(run_one, j) for j in jobs]
            for fut in cf.as_completed(futures):
                meta = fut.result()
                done += 1
                fails += meta['status'] != 'ok'
                report(meta, done, len(jobs))
                append_csv(csv_path, [meta])
    print('  %d/%d ok -> %s' % (done - fails, done, csv_path))
    return 1 if fails else 0


def report(meta, i, n):
    logz = '%.4f' % meta['logz'] if meta['logz'] is not None else '--'
    rss = ' rss=%sMB' % meta['peak_rss_mb'] if meta['peak_rss_mb'] else ''
    print('  [%d/%d] %-12s %-30s N=%-6d seed=%-3d logZ=%-14s %.1fs%s %s'
          % (i, n, meta['dataset'], meta['model'], meta['particles'], meta['seed'],
             logz, meta['wall_s'], rss,
             '' if meta['status'] == 'ok' else '<<< ' + meta['status']))


def total_ram_gb():
    try:
        with open('/proc/meminfo') as fh:
            for line in fh:
                if line.startswith('MemTotal:'):
                    return int(line.split()[1]) / 1024.0 / 1024.0
    except OSError:
        pass
    return 8.0


if __name__ == '__main__':
    sys.exit(main())
