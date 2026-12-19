#!/usr/bin/env python3
"""Stage 2 of run_exact_topo.py: rerun the histories within MARGIN nats of the best
screened one with N particles and REPS repeats; the others keep their screen value.

usage: refine_exact_topo.py SCREEN_JSON N REPS MARGIN [WORKERS] -> results/exact/results_refined_N<N>.json
"""
import json, math, os, sys
from concurrent.futures import ThreadPoolExecutor
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import run_exact_topo as R  # noqa: E402
import make_results_figures as F  # noqa: E402

screen = json.load(open(sys.argv[1]))
n, reps, margin = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
workers = int(sys.argv[5]) if len(sys.argv) > 5 else 30
mb = F.mrbayes()
tops = sorted(mb['topos'].items(), key=lambda x: -x[1])[:3]
best = max(max(t['per_history']) for t in screen['T'])
jobs = []
for ti, (t, _) in enumerate(tops):
    hs = R.rankings(t)
    for hi, v in enumerate(screen['T'][ti]['per_history']):
        if v > best - margin:
            spec = ';'.join('%d,%d' % m for m in hs[hi])
            jobs += [(ti, hi, '%d:%s' % (n, spec))] * reps
print('%d histories x %d reps at N=%d' % (len(jobs) // reps, reps, n), flush=True)
with ThreadPoolExecutor(workers) as ex:
    outs = list(ex.map(lambda j: R.run_batch([j[2]])[0], jobs))
z = {}
for (ti, hi, _), v in zip(jobs, outs):
    z.setdefault((ti, hi), []).append(v)
res = {'N': n, 'reps': reps, 'margin': margin, 'mrbayes': [p for _, p in tops], 'T': []}
boot = []
rng = np.random.default_rng(0)
for ti in range(3):
    ph = list(screen['T'][ti]['per_history'])
    refined = {}
    for (t, hi), v in z.items():
        if t == ti:
            v = np.array(v)
            ph[hi] = float(np.logaddexp.reduce(v) - math.log(len(v)))
            refined[hi] = v.tolist()
    res['T'].append(dict(log_pDT=float(np.logaddexp.reduce(ph)), per_history=ph, refined=refined))
lz = np.array([t['log_pDT'] for t in res['T']])
post = np.exp(lz - np.logaddexp.reduce(lz))
# bootstrap over the repeats of each refined history: the Monte Carlo error of the posterior
for b in range(2000):
    l = []
    for ti in range(3):
        ph = list(res['T'][ti]['per_history'])
        for hi, v in res['T'][ti]['refined'].items():
            s = rng.choice(v, len(v))
            ph[int(hi)] = float(np.logaddexp.reduce(s) - math.log(len(s)))
        l.append(np.logaddexp.reduce(ph))
    l = np.array(l); boot.append(np.exp(l - np.logaddexp.reduce(l)))
boot = np.array(boot)
res.update(posterior_top3=post.tolist(), posterior_sd=boot.std(0).tolist(),
           log_pD_top3=float(np.logaddexp.reduce(lz)), ss_logz=mb['ss'])
with open(os.path.join(R.OUT, 'results_refined_N%d.json' % n), 'w') as fh:
    json.dump(res, fh, indent=1)
print('log p(D,T):', np.round(lz, 3), ' sum T1-3 %.3f (MrBayes SS %.3f)' % (res['log_pD_top3'], mb['ss']))
print('posterior within T1-3:', np.round(post, 4), '+-', np.round(boot.std(0), 4))
print('MrBayes:', np.round(res['mrbayes'], 4))
