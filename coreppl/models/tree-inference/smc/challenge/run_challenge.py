#!/usr/bin/env python3
"""Weight traces for the challenge figures (primates, plain SMC).

Runs trace-primates.dppl for two arms, RUNS seeds each, at N particles:
  free  the plain sampler (uniform pair, Exponential(10) age)
  map   the merge order fixed to the MrBayes MAP history; only ages are sampled
and stores, per run and merge event:
  *_ess   ESS of the pre-resampling weights
  *_lme   log mean of the pre-resampling weights (the log Z increment)
  *_post  mean log weight of the particles that survive resampling
in results/challenge/primates_trace.npz, read by make_challenge_figures.py.

Run from coreppl/models/tree-inference/smc/:  python3 challenge/run_challenge.py
"""
import argparse
import os
import subprocess
import tempfile

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SMC = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(SMC, '..', '..', '..', '..'))
OUT = os.path.join(SMC, 'results', 'challenge', 'primates_trace.npz')
BIN = os.path.join(REPO, 'build', 'challenge', 'trace-primates')

# MrBayes MAP history: leaf pairs (x, y) naming the subtrees merged at each event.
# 0 Tarsius, 1 Lemur, 2 Homo, 3 Pan, 4 Gorilla, 5 Pongo, 6 Hylobates,
# 7 M. fuscata, 8 M. mulatta, 9 M. fascicularis, 10 M. sylvanus, 11 Saimiri.
MAP_HISTORY = '7,8;2,3;9,7;4,2;10,7;5,2;6,2;0,1;7,2;11,2;0,2'


def compile_model():
    os.makedirs(os.path.dirname(BIN), exist_ok=True)
    libs = 'coreppl=%s' % os.path.join(REPO, 'coreppl', 'src')
    if os.environ.get('MCORE_LIBS'):
        libs = os.environ['MCORE_LIBS'] + ':' + libs
    subprocess.run(['cppl', os.path.join(HERE, 'trace-primates.dppl'), '--output', BIN],
                   check=True, env=dict(os.environ, MCORE_LIBS=libs))


def read_trace(path):
    pre, post = {}, {}
    with open(path) as fh:
        for line in fh:
            tag, n, w = line.split()
            d = pre if tag == '[STEP]' else post
            d.setdefault(int(n[2:]), []).append(float(w[5:]))
    events = sorted(pre, reverse=True)
    return events, [np.array(pre[k]) for k in events], [np.array(post[k]) for k in events]


def ess(lw):
    w = np.exp(lw - lw.max())
    return w.sum() ** 2 / (w ** 2).sum()


def lme(lw):
    return lw.max() + np.log(np.mean(np.exp(lw - lw.max())))


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--particles', type=int, default=10000)
    ap.add_argument('--runs', type=int, default=30)
    args = ap.parse_args()

    if not os.path.exists(BIN):
        compile_model()
    out = {}
    with tempfile.TemporaryDirectory() as tmp:
        steps = os.path.join(tmp, 'steps.txt')
        for arm, spec in (('free', ''), ('map', MAP_HISTORY)):
            rows = {'ess': [], 'lme': [], 'post': []}
            for seed in range(1, args.runs + 1):
                subprocess.run([BIN], input='%d:%s:%s\n' % (args.particles, steps, spec),
                               text=True, check=True, stdout=subprocess.DEVNULL,
                               env=dict(os.environ, PPL_SEED=str(seed)))
                events, pre, post = read_trace(steps)
                rows['ess'].append([ess(x) for x in pre])
                rows['lme'].append([lme(x) for x in pre])
                rows['post'].append([x.mean() for x in post])
                print('  %s seed %d done' % (arm, seed), flush=True)
            for k, v in rows.items():
                out['%s_%s' % (arm, k)] = np.array(v)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    np.savez(OUT, roots=np.array(events), particles=args.particles, **out)
    print('wrote %s' % OUT)


if __name__ == '__main__':
    main()
