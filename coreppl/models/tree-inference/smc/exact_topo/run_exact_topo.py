#!/usr/bin/env python3
"""Exact posterior of the top MrBayes topologies under our coalescent model.

Every ranked history h has the same prior probability, so
    p(T | D)  ∝  p(D, T)  =  sum over the rankings h of T of  p(D, h).
forced-history runs SMC with the merge order fixed to h (only the ages are sampled),
so its Z-hat is an unbiased estimate of p(D, h); summing over all rankings gives an
unbiased estimate of p(D, T), with no topology search and hence no myopia.

usage: run_exact_topo.py N REPS [WORKERS]   -> results/exact/results_N<N>.json
"""
import itertools, json, math, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..'))
BIN = os.path.join(REPO, 'build', 'exact')
OUT = os.path.join(os.path.dirname(HERE), 'results', 'exact')
sys.path.insert(0, os.path.dirname(HERE))
import make_results_figures as F  # noqa: E402

NTAX = F.NTAX


def children(c, clades):
    """The two child clades (or leaves) of internal clade c."""
    subs = [d for d in clades if d < c]
    maximal = [d for d in subs if not any(d < e for e in subs)]
    covered = set().union(*maximal) if maximal else set()
    kids = maximal + [frozenset([x]) for x in c - covered]
    assert len(kids) == 2, (sorted(c), [sorted(k) for k in kids])
    return kids


def rankings(topo):
    """All merge orders (linear extensions: children before parents) of a topology."""
    clades = {c for c in set(topo) | {frozenset(range(NTAX))} if len(c) > 1}
    kids = {c: children(c, clades) for c in clades}
    out = []

    def rec(done, order):
        if len(order) == len(clades):
            out.append(list(order))
            return
        for c in clades:
            if c not in done and all(len(k) == 1 or k in done for k in kids[c]):
                done.add(c); order.append(c)
                rec(done, order)
                done.discard(c); order.pop()
    rec(set(), [])
    return [[(min(kids[c][0]), min(kids[c][1])) for c in o] for o in out]


def run_batch(lines):
    p = subprocess.run([os.path.join(BIN, 'forced-history-primates')], input='\n'.join(lines) + '\n',
                       capture_output=True, text=True, check=True)
    return [float(x) for x in p.stdout.split()]


def main():
    n, reps = int(sys.argv[1]), int(sys.argv[2])
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    mb = F.mrbayes()
    tops = sorted(mb['topos'].items(), key=lambda x: -x[1])[:3]
    jobs = []                                    # (topology index, history index, rep)
    hist = []
    for ti, (t, _) in enumerate(tops):
        hs = rankings(t)
        print('T%d: %d rankings' % (ti + 1, len(hs)), flush=True)
        for hi, h in enumerate(hs):
            hist.append((ti, hi, ';'.join('%d,%d' % m for m in h)))
    lines = [(ti, hi, r, '%d:%s' % (n, spec)) for ti, hi, spec in hist for r in range(reps)]
    chunk = 20
    batches = [lines[i:i + chunk] for i in range(0, len(lines), chunk)]
    with ThreadPoolExecutor(workers) as ex:
        outs = list(ex.map(lambda b: run_batch([l[3] for l in b]), batches))
    z = {}
    for b, o in zip(batches, outs):
        for (ti, hi, r, _), v in zip(b, o):
            z.setdefault((ti, hi), []).append(v)
    res = {'N': n, 'reps': reps, 'mrbayes': [p for _, p in tops], 'ss_logz': mb['ss'], 'T': []}
    for ti in range(len(tops)):
        # per history: log of the mean of Z-hat over reps (unbiased for p(D,h)); per topology: logsumexp
        lh = [np.logaddexp.reduce(np.array(z[(ti, hi)])) - math.log(reps)
              for hi in sorted(h for t, h in z if t == ti)]
        res['T'].append(dict(rankings=len(lh), log_pDT=float(np.logaddexp.reduce(lh)),
                             per_history=[float(x) for x in lh]))
    lz = np.array([t['log_pDT'] for t in res['T']])
    post = np.exp(lz - np.logaddexp.reduce(lz))
    res['posterior_top3'] = post.tolist()
    res['log_pD_top3'] = float(np.logaddexp.reduce(lz))
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, 'results_N%d.json' % n), 'w') as fh:
        json.dump(res, fh, indent=1)
    print('log p(D,T):', np.round(lz, 3), ' sum over T1-3: %.3f (MrBayes SS %.3f)'
          % (res['log_pD_top3'], mb['ss']))
    print('posterior within T1-3:', np.round(post, 4), ' MrBayes:', np.round(res['mrbayes'], 4))


if __name__ == '__main__':
    main()
