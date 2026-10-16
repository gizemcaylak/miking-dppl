#!/usr/bin/env python3
"""Exact marginal likelihood of the toy4 coalescent model, and the SMC arms.

check_lookahead_unbiased.py's Part C compares the toy4 lookahead arms to a
naive CorePPL run at N = 100,000 -- an anchor that is itself noisy and comes
from the same codebase. At n = 4 the marginal likelihood can be computed
outright instead, so the anchor becomes a number rather than an estimate.

The model's prior: at each of the 3 events an unordered pair of roots is drawn
uniformly (pickpair, models/coalescent-original-forced.mc, gives each pair
probability 1/C(k,2)), and the age increment is Exponential(10). That is a
uniform draw over the 3! * 3 * 1 ... more precisely prod_k C(k,2) = 6*3*1 = 18
ranked histories, times a 3-dimensional age integral:

    Z = (1/18) * sum_h  int p(D | h, t) * prod_i 10 exp(-10 t_i) dt

Each age integral is done by Gauss-Legendre under the substitution
v = exp(-4t/3) -- the JC69 transition probabilities are affine in v, and the
Exp(10) density becomes 7.5 * v^6.5 dv on (0,1). The obvious alternative
u = 1 - exp(-10t) leaves an algebraic (1-u)^(2/15) singularity that destroys
the convergence rate; it is still drifting in the fifth decimal at 60 nodes,
while the v form is flat to 12 digits from 30 nodes on.

Then the four predictors are run at N = 1,000 and compared to that number.

Cache: toy_results/exact_logz_cache.npz (delete to re-run the SMC arms).
"""
import itertools
import os
import subprocess
import time

import numpy as np

import mrbayes_trees as M

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, '..', '..', '..', '..'))
MODEL_SRC = os.path.join(SCRIPT_DIR, 'benchmarks',
                         'coalescent-original-lookahead-dist-toy4.mc')
MODEL_BIN = '/tmp/lookahead-dist-toy4'
CACHE = os.path.join(SCRIPT_DIR, 'toy_results', 'exact_logz_cache.npz')
TMP = ('/tmp/xz_steps.txt', '/tmp/xz_tl.txt', '/tmp/xz_sp.txt')

N_PARTICLES = 1000
N_RUNS = 40
# (label, lookN, beta, sel, m)
ARMS = [('naive (beta=0)', 3, 0.0, 0, 0),
        ('full sweep',     3, 1.0, 0, 0),
        ('random m=1',     3, 1.0, 0, 1),
        ('distance m=1',   3, 1.0, 1, 1)]

DATA = np.array(M.read_mc_data(os.path.join(SCRIPT_DIR, '..', 'data', 'toy4.mc')))
NTAX, NSITE = DATA.shape
LEAVES = [np.eye(4)[DATA[i]] for i in range(NTAX)]
PI = np.full(4, 0.25)


def jc_p(t):
    """JC69 transition matrices for a batch of branch lengths t -> (B,4,4).

    Matches the models' Q: -1 on the diagonal, 1/3 off it, so one time unit is
    one expected substitution per site and MrBayes branch lengths drop in
    unchanged.
    """
    e = np.exp(-4.0 * t / 3.0)
    P = np.empty(t.shape + (4, 4))
    P[...] = (0.25 - 0.25 * e)[..., None, None]
    d = np.arange(4)
    P[..., d, d] = (0.25 + 0.75 * e)[..., None]
    return P


def up(msg, t):
    """Pull a child message up a branch of length t (batched over t)."""
    P = jc_p(t)
    if msg.ndim == 2:
        msg = np.broadcast_to(msg, (t.shape[0],) + msg.shape)
    return np.einsum('blj,bij->bli', msg, P)


def histories():
    """The 18 ranked histories on 4 leaves, as merge-index sequences."""
    for p1 in itertools.combinations(range(4), 2):
        for p2 in itertools.combinations(range(3), 2):
            yield p1, p2


def loglik_batch(p1, p2, a1, a2, a3):
    """log p(D | history, ages) for a batch of age triples."""
    forest = [('L', i) for i in range(4)]
    n1 = (forest[p1[0]], forest[p1[1]], a1)
    r1 = [forest[i] for i in range(4) if i not in p1] + [n1]
    n2 = (r1[p2[0]], r1[p2[1]], a2)
    r2 = [r1[i] for i in range(3) if i not in p2] + [n2]
    n3 = (r2[0], r2[1], a3)

    def ev(nd):
        if nd[0] == 'L':
            return LEAVES[nd[1]], 0.0
        lm, la = ev(nd[0])
        rm, ra = ev(nd[1])
        age = nd[2]
        return up(lm, age - la) * up(rm, age - ra), age

    msg, _ = ev(n3)
    return np.sum(np.log(msg @ PI), axis=1)


def lse(x):
    mx = np.max(x)
    return mx + np.log(np.sum(np.exp(x - mx)))


def exact_logz(nq):
    """Marginal log-likelihood by 3-D Gauss-Legendre over v = exp(-4t/3)."""
    x, w = np.polynomial.legendre.leggauss(nq)
    v = 0.5 * (x + 1.0)
    w = 0.5 * w
    logw = np.log(7.5 * v ** 6.5 * w)       # Exp(10) density under v = e^(-4t/3)
    t = -0.75 * np.log(v)
    g = np.array(np.meshgrid(t, t, t, indexing='ij')).reshape(3, -1)
    lw = (logw[:, None, None] + logw[None, :, None] + logw[None, None, :]).ravel()
    a1, a2, a3 = g[0], g[0] + g[1], g[0] + g[1] + g[2]
    per = [lse(loglik_batch(p1, p2, a1, a2, a3) + lw) for p1, p2 in histories()]
    return lse(np.array(per)) - np.log(18.0)


def mc_logz(per_history, seed=0):
    """Stratified Monte Carlo over the same integral, as an arithmetic check.

    Independent of the quadrature (it samples the Exp(10) increments directly)
    but shares the history enumeration, so it validates the age integral only.
    """
    rng = np.random.default_rng(seed)
    means, vars_ = [], []
    for p1, p2 in histories():
        t = rng.exponential(0.1, size=(3, per_history))
        ll = loglik_batch(p1, p2, t[0], t[0] + t[1], t[0] + t[1] + t[2])
        lk = np.exp(ll - ll.max())
        means.append(ll.max() + np.log(lk.mean()))
        vars_.append(np.exp(2 * ll.max()) * lk.var(ddof=1) / per_history)
    z = np.exp(np.array(means))
    return float(np.log(z.mean())), float(np.sqrt(np.sum(vars_)) / 18 / z.mean())


def compile_model():
    print(f'Compiling {os.path.basename(MODEL_SRC)}...', flush=True)
    env = dict(os.environ, MCORE_LIBS=f'coreppl={REPO_ROOT}/coreppl/src')
    r = subprocess.run(['cppl', MODEL_SRC, '-m', 'smc-bpf', '--output', MODEL_BIN],
                       capture_output=True, text=True, env=env)
    if r.returncode != 0:
        raise RuntimeError(f'Compilation failed:\n{r.stderr}')


def run_arm(lookN, beta, sel, m):
    inp = (f'{N_PARTICLES}:{lookN}:{beta}:{sel}:{m}:'
           f'{TMP[0]}:{TMP[1]}:{TMP[2]}\n')
    r = subprocess.run([MODEL_BIN], input=inp, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(r.stderr[:2000])
    return float(open(TMP[1]).readline())


def main():
    print('=== Exact logZ, toy4 (18 ranked histories x 3-D age integral) ===')
    print(f'  {"nodes":>6s} {"logZ":>20s}')
    prev, exact = None, None
    for nq in (20, 30, 40, 60):
        z = exact_logz(nq)
        delta = '' if prev is None else f'   change {abs(z - prev):.2e}'
        print(f'  {nq:6d} {z:20.12f}{delta}')
        prev, exact = z, z
    mc, rel_se = mc_logz(200_000)
    # d(log Z) = dZ / Z, so the relative SE of Z-hat is the SE of log Z-hat.
    print(f'  stratified MC (3.6e6 draws): {mc:.6f} +/- {rel_se:.6f}'
          f'   gap to quadrature {abs(mc - exact) / rel_se:.2f} SE')
    print(f'\n  EXACT logZ = {exact:.10f}')

    if os.path.exists(CACHE):
        d = dict(np.load(CACHE, allow_pickle=True))
        print(f'\n(cached SMC arms: {CACHE})')
    else:
        compile_model()
        d = {}
        t0 = time.time()
        for lab, lookN, beta, sel, m in ARMS:
            vals = []
            for i in range(N_RUNS):
                vals.append(run_arm(lookN, beta, sel, m))
            d[lab] = np.array(vals)
            print(f'  {lab:16s} done ({time.time() - t0:.0f}s)', flush=True)
        os.makedirs(os.path.dirname(CACHE), exist_ok=True)
        np.savez(CACHE, **d)

    print(f'\n=== SMC arms, N = {N_PARTICLES}, {N_RUNS} runs, vs exact ===')
    print(f'  {"arm":16s} {"mean":>10s} {"SD":>7s} {"SE":>7s} '
          f'{"gap":>8s} {"gap/SE":>7s}')
    for lab, *_ in ARMS:
        v = d[lab]
        se_ = v.std(ddof=1) / np.sqrt(len(v))
        gap = v.mean() - exact
        print(f'  {lab:16s} {v.mean():10.4f} {v.std(ddof=1):7.4f} {se_:7.4f} '
              f'{gap:+8.4f} {gap / se_:+7.2f}')
    print('\n  logZ is downward-biased at finite N by Jensen (E[Z-hat] = Z but '
          'E[log Z-hat] <= log Z),\n  so a negative gap of order the SD is '
          'expected; what would indict an arm is a gap\n  that does not shrink '
          'as N grows, or a gap much larger than its neighbours.')


if __name__ == '__main__':
    main()
