#!/usr/bin/env python3
"""Six-taxon myopic toy: per sampler, the posterior probability of the MAP topology
((0,1),((2,3),(4,5))) (exact: 0.971, exact_topo/exact_toy.py) and log Z (exact:
-2613.25), mean over runs.

Run from coreppl/models/tree-inference/smc/:
  python3 analysis/toy_summary.py [EXPERIMENT] [N]      (default: toy 10000)
"""
import glob
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import make_results_figures as F  # noqa: E402

MAP_TOPOLOGY = sorted([[0, 1], [2, 3], [2, 3, 4, 5], [4, 5]])
MODELS = ['coalescent-original', 'coalescent-original-dist', 'coalescent-original-lookahead',
          'coalescent-original-lookahead-distpair']


def main(exp='toy', n=10000):
    print('%-40s %5s %16s %18s' % ('sampler', 'runs', 'P(MAP topology)', 'log Z (SD)'))
    for model in MODELS:
        p, z = [], []
        for od in sorted(glob.glob(os.path.join(F.RESULTS, exp, 'myopic_toy', model,
                                                'N%d' % n, 'seed*'))):
            if not os.path.exists(os.path.join(od, 'meta.json')):
                continue
            tops = F.run_summary(od, ntax=6)['topologies']
            p.append(sum(w for t, w in tops if sorted(t) == MAP_TOPOLOGY) /
                     sum(w for _, w in tops))
            z.append(F.meta(od)['logz'])
        if p:
            print('%-40s %5d %9.3f +- %.3f %10.2f (%.2f)' % (
                model, len(p), np.mean(p), np.std(p, ddof=1) / np.sqrt(len(p)),
                np.mean(z), np.std(z, ddof=1)))


if __name__ == '__main__':
    main(*(sys.argv[1:2] or ['toy']), *(map(int, sys.argv[2:3])))
