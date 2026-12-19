#!/usr/bin/env python3
"""Run PosetSMC (the authors' 2012 code) on our model, in the run_grid.py layout.

posetsmc/PosetSMC.java calls the authors' LAZYSMC pipeline with the JC69
likelihood and Exponential(10) increments of coalescent-original, and prints the
log Z estimate the CLI never reports. This script feeds it an alignment and
writes

  results/<experiment>/<dataset>/posetsmc/N<particles>/seed<s>/{particles.txt,meta.json}

Runs are serial (one at a time), so wall_s is a clean timing. A run whose
meta.json exists is skipped.

The jar is not in the repository: it comes from
https://www.stat.ubc.ca/~bouchard/PosetSMC/phylo-smc-alpha-r0.zip
(resources/rna-simple-classes.jar) and is looked up in $POSETSMC_JAR, default
~/.cache/posetsmc/rna-simple-classes.jar.

Usage, from the repository root:
  python3 coreppl/models/tree-inference/smc/run_posetsmc.py --dataset primates \
      --particles 1000 10000 --repeats 10
"""
import argparse
import json
import os
import re
import subprocess
import time
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.join(SCRIPT_DIR, '..', 'data')
SRC = os.path.join(SCRIPT_DIR, 'posetsmc')
BUILD = os.path.join(SCRIPT_DIR, 'results', '.posetsmc-classes')
JAR = os.environ.get('POSETSMC_JAR', os.path.expanduser('~/.cache/posetsmc/rna-simple-classes.jar'))

# Integer states of the CorePPL data files; the jar reads RNA. Any fixed mapping
# gives the same JC69 likelihood.
STATES = 'ACGU'


def read_dataset(name):
    """[(taxon, sequence)] from data/<name>.mc, in the taxon order the SMC models use."""
    with open(os.path.join(DATA_DIR, name + '.mc')) as fh:
        src = fh.read()
    if name == 'toy4':
        rows = re.findall(r'\[([\d, ]+)\]', src.split('let data', 1)[1])
    else:
        rows = re.findall(r'Leaf\s*\{age\s*=\s*0\.0,\s*seq\s*=\s*\[([\d, ]+)\]', src)
    seqs = []
    for i, r in enumerate(rows):
        # 4 marks an ambiguous site (a gap in the alignment); PosetSMC reads it as N.
        seqs.append(('seq%d' % (i + 1),
                     ''.join(STATES[int(x)] if int(x) < 4 else 'N' for x in r.split(','))))
    return seqs


def write_msf(seqs, path):
    """The MSF layout the jar's parser accepts (as it writes it itself)."""
    n = len(seqs[0][1])
    lines = ['PileUp', '', '', '', '   MSF:  %d  Type: P    Check:  666   .. ' % n, '']
    lines += [' Name: %s oo  Len:   %d  Check:  666  Weight:  1.00' % (t, n) for t, _ in seqs]
    lines += ['', '//', '', '', '']
    lines += ['%-15s %s' % (t, s) for t, s in seqs]
    with open(path, 'w') as fh:
        fh.write('\n'.join(lines) + '\n')


def build():
    """Compile the driver and the BitUtil stand-in against the jar; -> classpath."""
    srcs = [os.path.join(SRC, 'PosetSMC.java'),
            os.path.join(SRC, 'org', 'apache', 'lucene', 'util', 'BitUtil.java')]
    stamp = os.path.join(BUILD, 'PosetSMC.class')
    if not os.path.exists(stamp) or max(map(os.path.getmtime, srcs)) > os.path.getmtime(stamp):
        # No javac binary is needed: the JDK's compiler module has the same entry point.
        subprocess.run(['java', '-m', 'jdk.compiler/com.sun.tools.javac.Main', '-nowarn',
                        '-d', BUILD, '-cp', JAR] + srcs, check=True)
    return BUILD + os.pathsep + JAR


def run(cp, msf, n, seed, od, warmup=0):
    os.makedirs(od, exist_ok=True)
    parts = os.path.join(od, 'particles.txt')
    log = os.path.join(od, 'java.log')
    # wall_s is the driver's own timer around the measured run: loading the alignment,
    # inference and writing the particles, after an optional warm-up run in the same
    # JVM (--warmup) so the JIT has compiled the hot code. That is what run_grid.py's
    # process time covers for the native CorePPL binaries, minus their near-zero
    # start-up. The whole java process (JVM start-up and warm-up included) is kept
    # as wall_process_s.
    t0 = time.time()
    with open(log, 'w') as fh:
        extra = ['--warmup', str(warmup)] if warmup > 0 else []
        proc = subprocess.Popen(['java', '-Xmx28g', '-cp', cp, 'PosetSMC', msf, str(n), str(seed), parts] + extra,
                                stdout=fh, stderr=subprocess.STDOUT)
        # wait4 rather than proc.wait, to get this child's own peak RSS
        _, status, ru = os.wait4(proc.pid, 0)
    wall = time.time() - t0
    with open(log) as fh:
        text = fh.read()
    out = dict(re.findall(r'^(logz|wall_s) (\S+)$', text, re.M))
    meta = dict(model='posetsmc', particles=n, seed=seed,
                logz=float(out['logz']) if 'logz' in out else None,
                wall_s=float(out['wall_s']) if 'wall_s' in out else None,
                wall_process_s=round(wall, 3), warmup=warmup,
                peak_rss_mb=round(ru.ru_maxrss / 1024.0, 1),
                status='ok' if status == 0 and 'logz' in out else 'failed')
    with open(os.path.join(od, 'meta.json'), 'w') as fh:
        json.dump(meta, fh, indent=2)
    return meta


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--experiment', default='posetsmc')
    ap.add_argument('--dataset', default='primates')
    ap.add_argument('--particles', type=int, nargs='+', default=[1000])
    ap.add_argument('--repeats', type=int, default=10)
    ap.add_argument('--warmup', type=int, default=0,
                    help='particles of an untimed warm-up run in the same JVM before the timed one')
    args = ap.parse_args()
    if not os.path.exists(JAR):
        sys.exit('PosetSMC jar not found at %s (set POSETSMC_JAR)' % JAR)

    cp = build()
    base = os.path.join(SCRIPT_DIR, 'results', args.experiment, args.dataset)
    os.makedirs(base, exist_ok=True)
    msf = os.path.join(base, args.dataset + '.msf')
    write_msf(read_dataset(args.dataset), msf)
    for n in args.particles:
        for s in range(1, args.repeats + 1):
            od = os.path.join(base, 'posetsmc', 'N%d' % n, 'seed%d' % s)
            if os.path.exists(os.path.join(od, 'meta.json')):
                continue
            m = run(cp, msf, n, s, od, warmup=args.warmup)
            print('N=%-6d seed=%-2d %s logz=%s wall=%s' % (n, s, m['status'], m['logz'], m['wall_s']),
                  flush=True)


if __name__ == '__main__':
    main()
