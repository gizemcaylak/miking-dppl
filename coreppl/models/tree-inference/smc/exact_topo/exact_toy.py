#!/usr/bin/env python3
"""Exact topology posterior of the myopic toy (n = 6): every ranked history
(prod C(k,2) = 2700) run through forced-history-myopic_toy, REPS times at N particles.
p(T | D) ∝ sum over the rankings of T of p(D, h).   usage: exact_toy.py N REPS [WORKERS]"""
import itertools, json, math, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..'))
BIN = os.path.join(REPO, 'build', 'exact')
OUT = os.path.join(os.path.dirname(HERE), 'results', 'exact')
NT = 6

def histories():
    def rec(forest, order):
        if len(forest) == 1:
            yield list(order); return
        for a, b in itertools.combinations(range(len(forest)), 2):
            A, B = forest[a], forest[b]
            rest = [f for i, f in enumerate(forest) if i not in (a, b)] + [A | B]
            order.append((min(A), min(B), A | B))
            yield from rec(rest, order)
            order.pop()
    yield from rec([frozenset([i]) for i in range(NT)], [])

def main():
    n, reps = int(sys.argv[1]), int(sys.argv[2])
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    os.makedirs(OUT, exist_ok=True)
    hs = list(histories())
    print(len(hs), 'histories', flush=True)
    lines = ['%d:%s' % (n, ';'.join('%d,%d' % (x, y) for x, y, _ in h)) for h in hs]
    def run(chunk):
        p = subprocess.run([os.path.join(BIN, 'forced-history-myopic_toy')], input='\n'.join(chunk) + '\n',
                           capture_output=True, text=True, check=True)
        return [float(v) for v in p.stdout.split()]
    jobs = [lines[i:i + 50] for i in range(0, len(lines), 50)]
    z = np.zeros((reps, len(hs)))
    with ThreadPoolExecutor(workers) as ex:
        for r in range(reps):
            z[r] = np.concatenate(list(ex.map(run, jobs)))
    lh = np.logaddexp.reduce(z, axis=0) - math.log(reps)       # log mean Z-hat per history
    topo = [frozenset(c for _, _, c in h if len(c) < NT) for h in hs]
    keys = sorted(set(topo), key=lambda t: sorted(map(sorted, t)))
    lt = np.array([np.logaddexp.reduce(lh[[i for i, t in enumerate(topo) if t == k]]) for k in keys])
    post = np.exp(lt - np.logaddexp.reduce(lt))
    # bootstrap over reps for the Monte Carlo error
    rng = np.random.default_rng(0); boots = []
    for _ in range(500):
        zz = z[rng.integers(0, reps, reps)]
        l = np.logaddexp.reduce(zz, axis=0) - math.log(reps)
        b = np.array([np.logaddexp.reduce(l[[i for i, t in enumerate(topo) if t == k]]) for k in keys])
        boots.append(np.exp(b - np.logaddexp.reduce(b)))
    sd = np.array(boots).std(0)
    out = [dict(clades=[sorted(c) for c in k], p=float(p), sd=float(s)) for k, p, s in zip(keys, post, sd)]
    out.sort(key=lambda d: -d['p'])
    json.dump(dict(N=n, reps=reps, logZ=float(np.logaddexp.reduce(lt)),
                   topologies=out), open(os.path.join(OUT, 'toy_exact_N%d.json' % n), 'w'), indent=1)
    print('log p(D) = %.4f' % np.logaddexp.reduce(lt))
    for d in out[:8]:
        print('%.4f ± %.4f  %s' % (d['p'], d['sd'], d['clades']))

if __name__ == '__main__':
    main()
