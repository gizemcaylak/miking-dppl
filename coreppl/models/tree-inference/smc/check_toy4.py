#!/usr/bin/env python3
"""Correctness check: SMC log Z on the 4-taxon toy against MrBayes.

Runs the plain and lookahead arms of the toy4 driver (N = 1,000, 10 runs each)
and compares their log Z to the MrBayes stepping-stone estimate from
mrbayes/toy4_ss.nex, which uses the same JC69 model and a tree-age prior
matched to the coalescent (see tools/run_mrbayes.py).

log Z-hat is biased low at finite N (Jensen: E[Z-hat] = Z but E[log Z-hat] <=
log Z), so a small negative gap is expected. An arm that is off by much more
than its run-to-run SD is wrong.
"""
import os
import subprocess
import tempfile

import numpy as np

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, '..', '..', '..', '..'))
MODEL_SRC = os.path.join(SCRIPT_DIR, 'benchmarks',
                         'coalescent-original-lookahead-dist-toy4.dppl')

MRBAYES_LOGZ = -79.31   # mb mrbayes/toy4_ss.nex
N_PARTICLES = 1000
N_RUNS = 10
# (label, lookN, beta, sel, m)
ARMS = [('naive (beta=0)', 3, 0.0, 0, 0),
        ('full sweep',     3, 1.0, 0, 0),
        ('random m=1',     3, 1.0, 0, 1),
        ('distance m=1',   3, 1.0, 1, 1)]


def compile_model(binary):
    libs = f'coreppl={REPO_ROOT}/coreppl/src'
    if os.environ.get('MCORE_LIBS'):
        libs = os.environ['MCORE_LIBS'] + ':' + libs
    r = subprocess.run(['cppl', MODEL_SRC, '-m', 'smc-bpf', '--output', binary],
                       capture_output=True, text=True,
                       env=dict(os.environ, MCORE_LIBS=libs))
    if r.returncode != 0:
        raise RuntimeError(f'Compilation failed:\n{r.stderr}')


def run_arm(binary, tmp, lookN, beta, sel, m):
    steps, tl, sp = (os.path.join(tmp, f) for f in ('steps.txt', 'tl.txt', 'sp.txt'))
    inp = f'{N_PARTICLES}:{lookN}:{beta}:{sel}:{m}:{steps}:{tl}:{sp}\n'
    r = subprocess.run([binary], input=inp, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(r.stderr[:2000])
    with open(tl) as fh:
        return float(fh.readline())


def main():
    with tempfile.TemporaryDirectory() as tmp:
        binary = os.path.join(tmp, 'toy4')
        print(f'Compiling {os.path.basename(MODEL_SRC)}...', flush=True)
        compile_model(binary)
        print(f'\n=== toy4, N = {N_PARTICLES}, {N_RUNS} runs per arm, '
              f'vs MrBayes SS {MRBAYES_LOGZ} ===')
        print(f'  {"arm":16s} {"mean":>10s} {"SD":>7s} {"gap":>8s}')
        for lab, *args in ARMS:
            v = np.array([run_arm(binary, tmp, *args) for _ in range(N_RUNS)])
            print(f'  {lab:16s} {v.mean():10.4f} {v.std(ddof=1):7.4f} '
                  f'{v.mean() - MRBAYES_LOGZ:+8.4f}', flush=True)


if __name__ == '__main__':
    main()
