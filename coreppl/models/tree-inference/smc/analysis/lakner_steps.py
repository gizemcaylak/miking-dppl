#!/usr/bin/env python3
"""Per-dataset weight anatomy of the Lakner runs: how degenerate is resampling, and why.

For each dataset and seed, from steps.txt ([STEP] lines, one per particle per step):
  ESS/N of the applied weight at each step (median over steps, and the share of steps
  with ESS < 2 particles), the spread (SD over particles) of the raw likelihood gain and
  of the lookahead term dpsi = applied - raw, and log N for scale: N particles can only
  hold a weight spread of about log N nats before one particle takes all the weight.

Run from coreppl/models/tree-inference/smc/:
  python3 analysis/lakner_steps.py EXPERIMENT N [SEED ...]
  e.g. python3 analysis/lakner_steps.py lakner-final-1k 1000 1 2
"""
import collections
import math
import os
import re
import sys

import numpy as np

MODEL = 'coalescent-original-lookahead-distpair'
DATASETS = ('data27_1949 data29_2520 data36_1812 data41_1137 data50_1133 data50_378 '
            'data59_1824 data64_1008').split()
STEP = re.compile(r'\[STEP\] n=(\d+) raw=(\S+) psi=(\S+) applied=(\S+)')


def ess_frac(lw):
    lw = np.asarray(lw) - np.max(lw)
    w = np.exp(lw)
    return w.sum() ** 2 / (w ** 2).sum() / len(w)


def steps(od):
    by = collections.defaultdict(list)
    with open(os.path.join(od, 'steps.txt')) as fh:
        for line in fh:
            m = STEP.match(line)
            if m:
                by[int(m.group(1))].append((float(m.group(2)), float(m.group(4))))
    return by


def main(exp, n, seeds):
    print('%-12s %4s %9s %9s %9s %9s %7s' % ('dataset', 'seed', 'ESS/N med', 'ESS<2', 'SD raw',
                                             'SD dpsi', 'log N'))
    for d in DATASETS:
        for s in seeds:
            od = os.path.join('results', exp, d, MODEL, 'N%d' % n, 'seed%d' % s)
            if not os.path.exists(os.path.join(od, 'steps.txt')):
                continue
            by = steps(od)
            e, low, sr, sp = [], 0, [], []
            for k in sorted(by, reverse=True):
                a = np.array(by[k])
                f = ess_frac(a[:, 1])
                e.append(f)
                low += f * n < 2
                sr.append(a[:, 0].std())
                sp.append((a[:, 1] - a[:, 0]).std())
            print('%-12s %4d %9.4f %5d/%-3d %9.0f %9.0f %7.1f' % (
                d, s, np.median(e), low, len(e), np.median(sr), np.median(sp), math.log(n)))


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), [int(x) for x in sys.argv[3:]] or [1])
