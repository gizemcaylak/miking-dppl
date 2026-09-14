#!/usr/bin/env python3
"""Per-particle trace tables for the CorePPL tree-inference SMC.

Runs a CorePPL model with extra logging and turns the log into an HTML page with
one table per merge. Each row is one particle: the pair it merged and how close
that pair was, the log-likelihood gain, the forest log-likelihood, the lookahead
prediction (with every candidate pair it tried), the prediction taken back, the
weight, and whether resampling copied or swept it. A genealogy chart shows who
survives each resampling. A search bar filters the rows: words are matched in
the merged pair, the imagined merges or the whole row, optionally survivors only.

Models:
  lookahead  smc/models/coalescent-original-lookahead.mc, distance-guided (sel = 1)
  original   smc/models/coalescent-original.mc, no lookahead

The repository is never modified. `run` copies only the files the chosen driver
includes into a build directory, adds the logging there, compiles it once with
cppl (cached by content hash) and runs it. The logging draws no random numbers,
so a traced run produces the same particles as the normal binary with the same
seed.

Usage, from the repository root:

  # lookahead: 10 particles, lookN = 1, m = 1, seed 125
  python3 coreppl/models/tree-inference/smc/trace_tables.py run \\
      --dataset primates --particles 10 --lookN 1 --m 1 --seed 125

  # the plain coalescent-original algorithm, no lookahead
  python3 coreppl/models/tree-inference/smc/trace_tables.py run \\
      --model original --dataset primates --particles 10 --seed 125

  # re-render a traced run, e.g. with other clades highlighted
  python3 coreppl/models/tree-inference/smc/trace_tables.py html \\
      trace-runs/primates-lookahead-N10-L1-m1-s125 --highlight Tarsius,Lemur

`run` writes steps.txt, tl.txt, sp.txt, config.json and trace.html to
trace-runs/<dataset>-<model>-N<particles>[-L<lookN>-m<m>]-s<seed>/ (change with
--out and --html). The first run per model and dataset compiles, which takes a
minute or two; later runs reuse the binary. Needs `cppl` on PATH.
"""
import argparse
import collections
import hashlib
import html
import json
import math
import os
import re
import shutil
import subprocess
import sys
import time

F = frozenset
MINUS = '−'
RESAMPLE_FRAC = 0.7          # coreppl/src/infer-method.mc _resampleFracDefault; the drivers don't override it
TRACE_VERSION = 2            # bump when a patch below changes, to invalidate cached builds


def find_repo():
    d = os.path.dirname(os.path.abspath(__file__))
    while d != os.path.dirname(d):
        if os.path.isdir(os.path.join(d, 'coreppl', 'src')):
            return d
        d = os.path.dirname(d)
    sys.exit('cannot find the repository root (a directory containing coreppl/src)')


REPO = find_repo()
TREE = os.path.join(REPO, 'coreppl', 'models', 'tree-inference')

# ---------------------------------------------------------------------------------------
# Logging patches. Each is an exact (old, new) replacement that must match exactly once,
# so a change to the model fails loudly here instead of producing a wrong trace.
# ---------------------------------------------------------------------------------------
LOOKAHEAD_ROLLOUT = r'''
-- TRACE (trace_tables.py): predictW's distance-guided rollout re-run with every
-- candidate recorded. Same candidates, same order, same strict ">" choice and the
-- same accumulation, so its total equals psi; the script checks that on every row.
let traceIds = lam g. strJoin "," (map int2string g)
recursive let traceRollout = lam pm. lam sw. lam lt. lam dm. lam nl. lam trees. lam ids.
  lam maxAge. lam depth. lam m. lam acc. lam out.
  if eqi depth 0 then (acc, out) else
  let k = length trees in
  if lti k 2 then (acc, out) else
  let mm = if lti m 0 then negi m else m in
  let ps = closestPairs dm nl ids k (maxi mm 1) in
  let evals = map (lam p. evalPairBest pm sw lt trees maxAge p) ps in
  let best = foldl (lam b. lam c. if gtf c.0 b.0 then c else b) (head evals) (tail evals) in
  match best with (s, i, j, age, msg, tmsg) in
  let cands = map (lam c.
      match c with (cs, ci, cj, ca, _, _) in
      join [traceIds (get ids ci), "|", traceIds (get ids cj), "^",
            float2string (cladeDistIds dm nl (get ids ci) (get ids cj)), "^",
            float2string cs, "^", float2string ca]) evals in
  let entry = join [traceIds (get ids i), "|", traceIds (get ids j), "@", float2string s, "@",
                    float2string age, "@", strJoin "~" cands] in
  let parent = Node {age=age, msg=msg, left=get trees i, right=get trees j, lastWeight=tmsg} in
  let nt = join [slice trees 0 i, slice trees (addi i 1) j, slice trees (addi j 1) k, [parent]] in
  let nids = snoc (dropIdx2 ids i j k) (join [get ids i, get ids j]) in
  traceRollout pm sw lt dm nl nt nids age (subi depth 1) m (addf acc s) (snoc out entry)
end

recursive
let clusterLookahead ='''

PATCHES = {
    'lookahead': [
        ('model', '\nrecursive\nlet clusterLookahead =', LOOKAHEAD_ROLLOUT),
        ('model',
         '''  let applied = addf incrW (mulf beta (subf psi prevPsi)) in
  fileWriteString wc (join ["[STEP] n=", int2string n,
               " raw=", float2string incrW,
               " psi=", float2string psi,
               " applied=", float2string applied, "\\n"]);
  weight applied;
  resample;
  fileWriteString wc (join ["[POST] n=", int2string n,
               " raw=", float2string incrW, "\\n"]);''',
         '''  let applied = addf incrW (mulf beta (subf psi prevPsi)) in
  let traceForest = foldl (lam acc. lam t. addf acc (nodeTotal lt t)) 0. new_trees in
  match (if lti nEff 1 then (0., []) else traceRollout pm sw lt dm nl new_trees new_ids age nEff m 0. [])
    with (tracePsi, tracePred) in
  let traceL = traceIds (get ids pairs.0) in
  let traceR = traceIds (get ids pairs.1) in
  fileWriteString wc (join ["[STEP] n=", int2string n,
               " raw=", float2string incrW,
               " psi=", float2string psi,
               " applied=", float2string applied,
               " prev=", float2string maxAge, " age=", float2string age,
               " left=", traceL, " right=", traceR,
               " forestLL=", float2string traceForest,
               " prevPsi=", float2string prevPsi, " tracePsi=", float2string tracePsi,
               " before=", strJoin "|" (map traceIds ids),
               " pred=", (if null tracePred then "none" else strJoin "/" tracePred), "\\n"]);
  weight applied;
  resample;
  fileWriteString wc (join ["[POST] n=", int2string n,
               " raw=", float2string incrW, " age=", float2string age,
               " left=", traceL, " right=", traceR, "\\n"]);'''),
    ],
    'original': [
        ('model', 'include "matrix.mc"\n', 'include "matrix.mc"\ninclude "ext/file-ext.mc"\n'),
        ('model', '\nlet slice = lam seq. lam beg. lam mend.',
         '''
-- TRACE (trace_tables.py): leaf ids of a subtree, for the log.
recursive let traceLeafIds = lam tree.
  match tree with Leaf l then [l.id]
  else match tree with Node nd then join [traceLeafIds nd.left, traceLeafIds nd.right]
  else []
end
let traceIds = lam g. strJoin "," (map int2string g)

let slice = lam seq. lam beg. lam mend.'''),
        ('model', 'let cluster = lam q. lam trees. lam maxAge. lam seqLen. lam n.\n',
         'let cluster = lam q. lam trees. lam maxAge. lam seqLen. lam n. lam wc.\n'),
        ('model',
         '''  weight (negf lw_left);
  weight (negf lw_right);
  weight lw_node;
  resample;
  cluster q new_trees age seqLen (subi n 1)
''',
         '''  let traceForest = foldl (lam acc. lam t. addf acc (total_loglikes (getMsg t))) 0. new_trees in
  let traceL = traceIds (traceLeafIds leftChild) in
  let traceR = traceIds (traceLeafIds rightChild) in
  fileWriteString wc (join ["[STEP] n=", int2string n,
               " raw=", float2string (subf lw_node (addf lw_left lw_right)),
               " prev=", float2string maxAge, " age=", float2string age,
               " left=", traceL, " right=", traceR,
               " forestLL=", float2string traceForest,
               " before=", strJoin "|" (map (lam t. traceIds (traceLeafIds t)) trees), "\\n"]);
  weight (negf lw_left);
  weight (negf lw_right);
  weight lw_node;
  resample;
  fileWriteString wc (join ["[POST] n=", int2string n, " age=", float2string age,
               " left=", traceL, " right=", traceR, "\\n"]);
  cluster q new_trees age seqLen (subi n 1) wc
'''),
        ('model', '  cluster q trees 0.0 seqLength (length trees)', '  cluster q trees 0.0 seqLength (length trees) wc'),
        ('model', 'let model = lam trees. lam seqLength. lam q. lam initWeight.\n',
         'let model = lam trees. lam seqLength. lam q. lam initWeight. lam wc.\n'),
        ('driver', 'let modelI = (lam. model trees seqLength q initWeight) in',
         'match fileWriteOpen "steps.txt" with Some wc in\nlet modelI = (lam. model trees seqLength q initWeight wc) in'),
        ('driver', 'cps="partial"}) modelI in\n', 'cps="partial"}) modelI in\nfileWriteFlush wc;\nfileWriteClose wc;\n'),
    ],
}
LAYOUT = {
    'lookahead': ('smc/benchmarks/coalescent-original-lookahead-{}.mc', 'smc/models/coalescent-original-lookahead.mc'),
    'original': ('smc/benchmarks/coalescent-original-{}.mc', 'smc/models/coalescent-original.mc'),
}


# ---------------------------------------------------------------------------------------
# Build and run
# ---------------------------------------------------------------------------------------
def include_closure(driver):
    """Files under tree-inference/ reachable through relative includes, driver first."""
    seen, order, todo = set(), [], [driver]
    while todo:
        f = os.path.normpath(todo.pop())
        if f in seen:
            continue
        seen.add(f); order.append(f)
        for inc in re.findall(r'^include "([^"]+)"', open(f).read(), re.M):
            cand = os.path.normpath(os.path.join(os.path.dirname(f), inc))
            if os.path.isfile(cand) and cand.startswith(TREE + os.sep):
                todo.append(cand)
    return order


def build(model, dataset, build_root):
    drel, mrel = LAYOUT[model]
    driver = os.path.join(TREE, drel.format(dataset))
    if not os.path.isfile(driver):
        sys.exit('no driver %s for dataset %r' % (os.path.relpath(driver, REPO), dataset))
    files = include_closure(driver)
    modelf = os.path.join(TREE, mrel)
    if modelf not in files:
        sys.exit('%s does not include %s' % (os.path.relpath(driver, REPO), mrel))
    texts = {f: open(f).read() for f in files}
    for which, old, new in PATCHES[model]:
        f = driver if which == 'driver' else modelf
        n = texts[f].count(old)
        if n != 1:
            sys.exit('cannot add logging to %s: expected this text exactly once, found it %d times:\n%s'
                     % (os.path.relpath(f, REPO), n, old))
        texts[f] = texts[f].replace(old, new)
    h = hashlib.sha1(('v%d %s %s' % (TRACE_VERSION, model, dataset)).encode())
    for f in files:
        h.update(os.path.relpath(f, TREE).encode()); h.update(texts[f].encode())
    key = h.hexdigest()[:16]
    bdir = os.path.join(build_root, key)
    binary = os.path.join(bdir, 'trace-' + os.path.basename(driver)[:-3])
    if os.path.isfile(binary):
        print('using cached traced binary', binary)
        return binary
    if shutil.which('cppl') is None:
        sys.exit('cppl is not on PATH')
    src = os.path.join(bdir, 'tree-inference')
    for f in files:
        dst = os.path.join(src, os.path.relpath(f, TREE))
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(dst, 'w') as fh:
            fh.write(texts[f])
    env = dict(os.environ)
    libs = [p for p in env.get('MCORE_LIBS', '').split(':') if p and not p.startswith('coreppl=')]
    env['MCORE_LIBS'] = ':'.join(['coreppl=' + os.path.join(REPO, 'coreppl', 'src')] + libs)
    print('compiling traced %s (%s) into %s ...' % (os.path.relpath(driver, REPO), model, bdir), flush=True)
    t0 = time.time()
    p = subprocess.run(['cppl', os.path.join(src, os.path.relpath(driver, TREE)), '--output', binary],
                       env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
    if p.returncode != 0 or not os.path.isfile(binary):
        sys.exit('cppl failed:\n' + p.stdout[-4000:])
    print('compiled in %.0f s' % (time.time() - t0))
    return binary


def run(binary, cfg, out):
    os.makedirs(out, exist_ok=True)
    for f in ('steps.txt', 'tl.txt', 'sp.txt'):
        if os.path.exists(os.path.join(out, f)):
            os.remove(os.path.join(out, f))
    if cfg['model'] == 'lookahead':
        line = '%d:%d:%s:1:%d:steps.txt:tl.txt:sp.txt' % (cfg['particles'], cfg['lookN'], repr(float(cfg['beta'])), cfg['m'])
    else:
        line = '%d:tl.txt:sp.txt' % cfg['particles']
    env = dict(os.environ, PPL_SEED=str(cfg['seed']), OPENBLAS_NUM_THREADS='1')
    print('running', ' '.join('%s=%s' % kv for kv in sorted(cfg.items())), flush=True)
    t0 = time.time()
    with open(os.path.join(out, 'run.log'), 'w') as log:
        p = subprocess.run([binary], input=line + '\n', cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT,
                           universal_newlines=True)
    if p.returncode != 0:
        sys.exit('the run failed (exit %d); see %s' % (p.returncode, os.path.join(out, 'run.log')))
    cfg = dict(cfg, seconds=round(time.time() - t0, 2))
    with open(os.path.join(out, 'config.json'), 'w') as fh:
        json.dump(cfg, fh, indent=1)
    return cfg


# ---------------------------------------------------------------------------------------
# Data: alignment (for distances), taxon names, display groups
# ---------------------------------------------------------------------------------------
PRIMATES_NAMES = ['Tarsius', 'Lemur', 'Homo', 'Pan', 'Gorilla', 'Pongo', 'Hylobates',
                  'M. fuscata', 'M. mulatta', 'M. fascicularis', 'M. sylvanus', 'Saimiri']
PRIMATES_GROUPS = [('apes', [2, 3, 4, 5, 6]), ('great apes', [2, 3, 4, 5]), ('macaques', [7, 8, 9, 10])]
PRIMATES_ORDER = [0, 1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10]
PRIMATES_HIGHLIGHT = [[0, 1], [1, 7, 8, 9, 10]]


def load_alignment(model, dataset):
    driver = os.path.join(TREE, LAYOUT[model][0].format(dataset))
    for f in include_closure(driver):
        txt = open(f).read()
        m = re.search(r'^let data = \[(.*?)\n\]', txt, re.S | re.M)
        if not m:
            continue
        rows = [[int(x) for x in r.replace('\n', ' ').split(',') if x.strip()]
                for r in re.findall(r'\[([^\[\]]*)\]', m.group(1))]
        sc = re.search(r'^let siteCounts = \[([^\]]*)\]', txt, re.M)
        counts = [int(x) for x in sc.group(1).split(',')] if sc else [1] * len(rows[0])
        names = None
        tn = re.search(r'Taxa ids \(row order\):(.*)', txt)
        if tn:
            names = {int(i): n.replace('_', ' ') for i, n in re.findall(r'(\d+)=(\S+)', tn.group(1))}
            names = [names.get(i, 't%d' % i) for i in range(len(rows))]
        return rows, counts, names
    sys.exit('no `let data = [...]` found in the files %s includes' % os.path.relpath(driver, REPO))


def distance_matrix(rows, counts):
    """Share of differing sites, gaps (4) skipped, weighted by site counts -- as the lookahead drivers."""
    n = len(rows)
    dm = [[0.0] * n for _ in range(n)]
    for a in range(n):
        for b in range(a + 1, n):
            diff = tot = 0
            for x, y, c in zip(rows[a], rows[b], counts):
                if x != 4 and y != 4:
                    tot += c; diff += c if x != y else 0
            dm[a][b] = dm[b][a] = diff / max(tot, 1)
    return dm


def clade_dist(dm, a, b):
    return sum(dm[i][j] for i in a for j in b) / (len(a) * len(b))


# ---------------------------------------------------------------------------------------
# Parse the trace log
# ---------------------------------------------------------------------------------------
KV = re.compile(r'(\w+)=(\S+)')


def ids(s):
    return [int(x) for x in s.split(',')]


def parse_pred(s):
    if s == 'none':
        return []
    out = []
    for ent in s.split('/'):
        pair, gain, age, cands = ent.split('@')
        l, r = pair.split('|')
        cl = []
        for c in cands.split('~'):
            cp, cd, cg, ca = c.split('^')
            a, b = cp.split('|')
            cl.append({'left': ids(a), 'right': ids(b), 'dist': float(cd), 'gain': float(cg), 'age': float(ca)})
        out.append({'left': ids(l), 'right': ids(r), 'gain': float(gain), 'age': float(age), 'cands': cl})
    return out


def parse_trace(run_dir, cfg, dm):
    steps, post = collections.defaultdict(list), collections.defaultdict(list)
    with open(os.path.join(run_dir, 'steps.txt')) as fh:
        for line in fh:
            if line.startswith('[STEP]'):
                kv = dict(KV.findall(line))
                if 'before' not in kv:
                    sys.exit('%s has no trace fields: it was not written by a traced binary (use `run`)' % run_dir)
                r = {'n': int(kv['n']), 'prev': kv['prev'], 'age': kv['age'], 'left': ids(kv['left']),
                     'right': ids(kv['right']), 'raw': float(kv['raw']), 'forestLL': float(kv['forestLL']),
                     'before': [ids(g) for g in kv['before'].split('|')]}
                if cfg['model'] == 'lookahead':
                    r.update(psi=float(kv['psi']), prevPsi=float(kv['prevPsi']), applied=float(kv['applied']),
                             pred=parse_pred(kv['pred']))
                    tp = float(kv['tracePsi'])
                    assert abs(tp - r['psi']) <= 1e-9 * max(1.0, abs(r['psi'])), \
                        'traced rollout %r != psi %r: is this run sel = 1?' % (tp, r['psi'])
                else:
                    r.update(psi=0.0, prevPsi=0.0, applied=r['raw'], pred=[])
                steps[r['n']].append(r)
            elif line.startswith('[POST]'):
                kv = dict(KV.findall(line))
                post[int(kv['n'])].append((kv['age'], kv['left'], kv['right']))
    if not steps:
        sys.exit('no [STEP] lines in %s' % os.path.join(run_dir, 'steps.txt'))
    ntaxa = max(steps)
    N = len(steps[ntaxa])
    out, prev_by_age, resampled_prev = [], None, True
    for n in range(ntaxa, 1, -1):
        rs = steps[n]
        assert len(rs) == N, 'merge %d has %d particles, expected %d' % (ntaxa - n + 1, len(rs), N)
        for r in rs:
            roots = [F(g) for g in r['before']]
            d = clade_dist(dm, r['left'], r['right'])
            allp = [clade_dist(dm, a, b) for i, a in enumerate(roots) for b in roots[i + 1:]]
            r['dist'] = d
            r['rank'] = 1 + sum(x < d - 1e-12 for x in allp)
            r['npairs'] = len(allp)
            for s in r['pred']:
                for c in s['cands']:
                    assert abs(clade_dist(dm, c['left'], c['right']) - c['dist']) < 1e-9, 'distance mismatch'
            if prev_by_age is None:
                r['parent'], base = None, 0.0
            else:
                # a parent has this merge age and left exactly this forest behind
                cands = [p for p in prev_by_age.get(r['prev'], []) if p['after'] == F(roots)]
                assert cands, 'merge %d: no parent found for a particle' % (ntaxa - n + 1)
                par = cands[0]
                r['parent'], base = par['slot'], (0.0 if resampled_prev else par['acc'])
            r['acc'] = base + r['applied']
            r['clade'] = F(r['left'] + r['right'])
            r['key'] = (r['age'], ','.join(map(str, r['left'])), ','.join(map(str, r['right'])))
            r['after'] = F([g for g in roots if g != F(r['left']) and g != F(r['right'])] + [r['clade']])
        rs.sort(key=lambda r: (-1 if r['parent'] is None else r['parent'], float(r['age'])))
        for i, r in enumerate(rs):
            r['slot'] = i + 1
        mx = max(r['acc'] for r in rs)
        w = [math.exp(r['acc'] - mx) for r in rs]
        Z = sum(w)
        ess = Z * Z / sum(x * x for x in w)
        for r, x in zip(rs, w):
            r['share'] = x / Z
        copies = collections.Counter(post[n])
        same = collections.Counter(r['key'] for r in rs)
        for r in rs:            # identical merges at an identical age can't be told apart: split their copies
            c, k = copies.get(r['key'], 0), same[r['key']]
            r['copies'] = c // k + (c % k if r is next(x for x in rs if x['key'] == r['key']) else 0)
        assert sum(r['copies'] for r in rs) == N, 'merge %d: %d survivors logged' % (ntaxa - n + 1, sum(copies.values()))
        resampled = not (RESAMPLE_FRAC * N < ess)
        if not resampled and any(r['copies'] != 1 for r in rs):
            resampled = True      # float-level disagreement at the threshold: trust the runtime's copies
        out.append({'merge': ntaxa - n + 1, 'n': n, 'ess': ess, 'resampled': resampled, 'particles': rs})
        prev_by_age = collections.defaultdict(list)
        for r in rs:
            prev_by_age[r['age']].append(r)
        resampled_prev = resampled
    return out


# ---------------------------------------------------------------------------------------
# HTML
# ---------------------------------------------------------------------------------------
CSS = r'''
:root {
  --paper: #F2F4F3; --surface: #FBFCFB; --ink: #16201E; --muted: #5B6865; --rule: #D2D9D6;
  --hi: #ECF0EE; --stub: #A3AEAA; --a: #1C6784; --a-tint: #DCEAF0; --b: #9A5A0C; --b-tint: #F3E5D1;
  --f-sans: "Barlow Semi Condensed", "Arial Narrow", "Helvetica Neue", Arial, sans-serif;
  --f-serif: "Source Serif 4", "Iowan Old Style", Georgia, serif;
  --f-mono: "IBM Plex Mono", ui-monospace, Menlo, Consolas, monospace;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --paper: #101614; --surface: #161F1D; --ink: #E1E8E5; --muted: #97A4A0; --rule: #29332F;
    --hi: #1C2724; --stub: #5F6C68; --a: #6CB6D2; --a-tint: #16323D; --b: #E09E4B; --b-tint: #38291A;
  }
}
:root[data-theme="dark"] {
  --paper: #101614; --surface: #161F1D; --ink: #E1E8E5; --muted: #97A4A0; --rule: #29332F;
  --hi: #1C2724; --stub: #5F6C68; --a: #6CB6D2; --a-tint: #16323D; --b: #E09E4B; --b-tint: #38291A;
}
* { box-sizing: border-box; }
body { margin: 0; background: var(--paper); color: var(--ink); font: 400 16px/1.55 var(--f-serif);
       padding-inline: 20px; padding-block: 36px 80px; }
.wrap { max-width: 1320px; margin-inline: auto; }
.prose { max-width: 720px; }
.meta { font: 500 13px/1.3 var(--f-sans); letter-spacing: 0.07em; text-transform: uppercase; color: var(--muted); }
h1 { font: 600 38px/1.08 var(--f-sans); margin: 10px 0 0; text-wrap: balance; }
h2 { font: 600 25px/1.15 var(--f-sans); margin: 48px 0 10px; }
.eyebrow { display: block; font: 500 12.5px/1.2 var(--f-sans); letter-spacing: 0.07em; text-transform: uppercase; color: var(--muted); margin-bottom: 5px; }
p { margin: 0 0 12px; }
a { color: var(--a); }
.num { font-family: var(--f-mono); font-variant-numeric: tabular-nums; font-size: 0.86em; }
ol.how { display: grid; gap: 7px; padding-left: 22px; margin: 10px 0; }
.facts { display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 12px; margin: 20px 0; max-width: 1000px; }
.fact { border-top: 2px solid var(--rule); padding-top: 7px; font: 400 14.5px/1.4 var(--f-sans); }
.fact b { display: block; font: 600 19px/1.2 var(--f-sans); }
.key { display: flex; flex-wrap: wrap; gap: 6px 18px; font: 400 14px/1.3 var(--f-sans); color: var(--muted); margin: 8px 0; }
.key span { display: inline-flex; align-items: center; gap: 6px; }
.key i { display: inline-block; width: 10px; height: 10px; border-radius: 50%; border: 2px solid var(--stub); background: var(--surface); }
.key i.k { background: var(--ink); border-color: var(--ink); }
.key i.ha { border-color: var(--a); } .key i.hb { border-color: var(--b); }
.gen { background: var(--surface); border: 1px solid var(--rule); border-radius: 6px; padding: 10px 12px 4px; overflow-x: auto; }
.gen svg { display: block; min-width: 700px; width: 100%; height: auto; }
svg .edge { stroke: var(--stub); stroke-width: 1; }
svg .dot { stroke-width: 1.6; fill: var(--surface); stroke: var(--stub); }
svg .dot.kept { fill: var(--ink); stroke: var(--ink); }
svg .dot.ha { stroke: var(--a); stroke-width: 2.6; } svg .dot.kept.ha { fill: var(--a); }
svg .dot.hb { stroke: var(--b); stroke-width: 2.6; } svg .dot.kept.hb { fill: var(--b); }
svg .cap { fill: var(--muted); font-family: var(--f-sans); }
svg a text { fill: var(--a); }
svg .capd { fill: var(--ink); font-family: var(--f-sans); font-weight: 500; }
.sum, .note { font: 400 15px/1.45 var(--f-sans); max-width: 980px; }
.tablewrap { overflow-x: auto; margin: 8px 0 4px; }
table { border-collapse: collapse; width: 100%; min-width: 1100px; font: 400 13.5px/1.3 var(--f-sans); }
table.bymerge { min-width: 560px; width: auto; margin-bottom: 10px; }
.note { border-left: 3px solid var(--a); padding-left: 14px; margin: 16px 0 0; }
th, td { text-align: left; padding: 6px 9px 6px 0; border-bottom: 1px solid var(--rule); vertical-align: top; }
th { font: 500 11px/1.2 var(--f-sans); letter-spacing: 0.05em; text-transform: uppercase; color: var(--muted); vertical-align: bottom; }
th.grp { color: var(--ink); border-bottom: 2px solid var(--rule); }
td.r, th.r { text-align: right; }
td .num { font-size: 12.5px; }
tr.gone td { color: var(--muted); }
tr.keep td { background: var(--hi); }
tr.keep td.cp { font-weight: 600; color: var(--ink); }
tr.ha td.pair { box-shadow: inset 3px 0 0 var(--a); padding-left: 6px; }
tr.hb td.pair { box-shadow: inset 3px 0 0 var(--b); padding-left: 6px; }
.rk, .tried { color: var(--muted); font-size: 11.5px; }
.im + .im { margin-top: 3px; }
.checks { font: 400 14.5px/1.45 var(--f-sans); color: var(--muted); max-width: 900px; }
[hidden] { display: none !important; }
.toolbar { position: sticky; top: 0; z-index: 5; display: flex; flex-wrap: wrap; align-items: center; gap: 8px 12px;
           padding: 10px 0; margin: 18px 0 0; background: var(--paper); border-bottom: 1px solid var(--rule);
           font: 400 14.5px/1.3 var(--f-sans); }
.toolbar input[type=search], .toolbar select { font: inherit; color: var(--ink); background: var(--surface);
           border: 1px solid var(--rule); border-radius: 4px; padding: 5px 8px; }
.toolbar input[type=search] { width: 16rem; max-width: 100%; }
.toolbar input:focus-visible, .toolbar select:focus-visible { outline: 2px solid var(--a); outline-offset: 1px; }
.toolbar .chk { display: inline-flex; gap: 5px; align-items: center; }
section[id] { scroll-margin-top: 70px; }
.match { margin: 6px 0 0; }
'''


class Namer:
    def __init__(self, ntaxa, names, groups, order, italic):
        self.names = names or ['t%d' % i for i in range(ntaxa)]
        self.groups = sorted(((F(g), n) for n, g in groups), key=lambda x: -len(x[0]))
        self.order = order or list(range(ntaxa))
        self.italic = italic

    def pos(self, c):
        return min(self.order.index(x) for x in c)

    def taxon(self, i):
        return '<em>%s</em>' % html.escape(self.names[i]) if self.italic else html.escape(self.names[i])

    def clade(self, c):
        rest, parts = set(c), []
        for g, n in self.groups:
            if g <= rest:
                parts.append((self.pos(g), html.escape(n))); rest -= g
        parts += [(self.order.index(x), self.taxon(x)) for x in rest]
        parts = [p for _, p in sorted(parts)]
        return parts[0] if len(parts) == 1 else '{' + ', '.join(parts) + '}'

    def pair(self, a, b):
        a, b = sorted((a, b), key=self.pos)
        return '%s + %s' % (self.clade(a), self.clade(b))


def plain(fragment):
    """Text of an HTML fragment, lower-cased, safe to put in an attribute."""
    return html.escape(html.unescape(re.sub(r'<[^>]+>', ' ', fragment)).lower(), quote=True)


SEARCH_JS = r'''
(function () {
  var q = document.getElementById('q'), where = document.getElementById('where'),
      kept = document.getElementById('kept'), jump = document.getElementById('jump'),
      count = document.getElementById('count');
  var rows = Array.prototype.slice.call(document.querySelectorAll('tr[data-pair]'));
  function norm(t) { return ' ' + t.toLowerCase().replace(/[{},+·|]/g, ' ').replace(/\s+/g, ' ').trim() + ' '; }
  rows.forEach(function (tr) {
    tr._pair = norm(tr.getAttribute('data-pair'));
    tr._imag = norm(tr.getAttribute('data-imag') || '');
    tr._sec = tr.closest('section');
  });
  function apply() {
    var terms = norm(q.value).trim().split(' ').filter(Boolean);
    var mode = where.value, onlyKept = kept.checked, total = 0, per = new Map();
    rows.forEach(function (tr) {
      var hay = mode === 'row' ? (tr._row || (tr._row = norm(tr.textContent))) : (mode === 'imag' ? tr._imag : tr._pair);
      var ok = (!onlyKept || tr.getAttribute('data-kept') === '1') &&
               terms.every(function (t) { return hay.indexOf(t) >= 0; });
      tr.hidden = !ok;
      if (ok) total++;
      var c = per.get(tr._sec) || [0, 0];
      c[0] += ok ? 1 : 0; c[1] += 1; per.set(tr._sec, c);
    });
    var active = terms.length > 0 || onlyKept;
    per.forEach(function (c, sec) {
      var m = sec.querySelector('.match');
      if (m) m.textContent = active ? c[0] + ' of ' + c[1] + ' listed particles match' : '';
    });
    count.textContent = active ? total + ' matching rows' : '';
  }
  var timer;
  q.addEventListener('input', function () { clearTimeout(timer); timer = setTimeout(apply, 150); });
  where.addEventListener('change', apply);
  kept.addEventListener('change', apply);
  jump.addEventListener('change', function () {
    var el = document.getElementById(jump.value);
    if (el) el.scrollIntoView();
  });
})();
'''


def fmt(v):
    return (MINUS if v < 0 else '') + '{:,.1f}'.format(abs(v))


def signed(v):
    return (MINUS if v < 0 else '+') + '{:,.1f}'.format(abs(v))


def ordinal(k):
    return '%dth' % k if 10 <= k % 100 <= 20 else '%d%s' % (k, {1: 'st', 2: 'nd', 3: 'rd'}.get(k % 10, 'th'))


def sci(x):
    if x <= 0:
        return '0'
    e = math.floor(math.log10(x)); m = round(x / 10 ** e)
    if m == 10:
        m, e = 1, e + 1
    return '%d × 10<sup>%s%d</sup>' % (m, MINUS if e < 0 else '', abs(e)) if e < -2 else '%.2g' % x


def genealogy(tr, hl):
    N = len(tr[0]['particles'])
    X0, DX, Y0, DY = 58, 76, 34, max(9, min(20, 220 // max(N - 1, 1)))
    K = len(tr)
    W, H = X0 + DX * (K - 1) + 60, Y0 + DY * (N - 1) + 22
    X = lambda k: X0 + DX * (k - 1)
    Y = lambda s: Y0 + DY * (s - 1)
    out = []
    for s in tr:
        k = s['merge']
        out.append('<a href="#m%d"><text x="%.1f" y="16" class="cap" font-size="11.5" text-anchor="middle">merge %d</text></a>' % (k, X(k), k))
        for r in s['particles']:
            if r['parent'] is not None:
                out.append('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" class="edge"/>' % (X(k - 1) + 4, Y(r['parent']), X(k) - 4, Y(r['slot'])))
    rad = 4.5 if DY >= 14 else 3.2
    for s in tr:
        k = s['merge']
        for r in s['particles']:
            cls = 'dot' + (' kept' if r['copies'] else '') + ''.join(' h' + t for c, t in hl if r['clade'] == c)
            out.append('<circle cx="%.1f" cy="%.1f" r="%s" class="%s"><title>merge %d, #%d: weight %s, %s</title></circle>'
                       % (X(k), Y(r['slot']), rad, cls, k, r['slot'], fmt(r['acc']), ('×%d' % r['copies']) if r['copies'] else 'swept'))
            if r['copies'] and DY >= 14:
                out.append('<text x="%.1f" y="%.1f" class="capd" font-size="10.5">×%d</text>' % (X(k) + 7, Y(r['slot']) - 6, r['copies']))
    if DY >= 14:
        for sl in range(1, N + 1):
            out.append('<text x="%d" y="%.1f" class="cap" font-size="10.5" text-anchor="end">#%d</text>' % (X0 - 16, Y(sl) + 3.5, sl))
    return ('<svg viewBox="0 0 %d %d" role="img" aria-label="Genealogy: one column per merge, one dot per particle; '
            'filled dots survive resampling.">%s</svg>' % (W, H, ''.join(out)))


def render(tr, cfg, namer, hl, max_rows, logz, note=None):
    look = cfg['model'] == 'lookahead'
    beta = float(cfg.get('beta', 1.0))
    N = len(tr[0]['particles'])
    accum = any(not s['resampled'] for s in tr[:-1])
    sections = []
    truncated = False
    for s in tr:
        k, rs = s['merge'], s['particles']
        for r in rs:                       # displayed parts add up exactly when beta = 1
            r['g1'], r['ll1'], r['p1'], r['b1'] = (round(r[x], 1) for x in ('raw', 'forestLL', 'psi', 'prevPsi'))
            r['w1'] = round(r['g1'] + r['p1'] - r['b1'], 1) if beta == 1.0 else round(r['applied'], 1)
        by_w = sorted(rs, key=lambda r: -r['acc'])
        kept = sorted([r for r in rs if r['copies']], key=lambda r: -r['copies'])
        shown = rs
        if len(rs) > max_rows:
            keep_ids = {id(r) for r in kept[:max_rows]}
            for r in by_w:
                if len(keep_ids) >= max_rows:
                    break
                keep_ids.add(id(r))
            shown = sorted((r for r in rs if id(r) in keep_ids), key=lambda r: -r['acc'])
        parents = {r['parent'] for r in rs}
        kept_txt = '; '.join('#%d (%s) ×%d' % (r['slot'], namer.pair(r['left'], r['right']), r['copies']) for r in kept[:6])
        if len(kept) > 6:
            kept_txt += '; and %d more' % (len(kept) - 6)
        sm = ['<b>Kept:</b> %s. <b>Swept:</b> %d.' % (kept_txt, N - len(kept))] if s['resampled'] else \
             ['<b>Not resampled</b> (ESS above %s): every particle carries its weight to the next merge.' % fmt(RESAMPLE_FRAC * N)]
        if len(by_w) > 1 and s['resampled']:
            d = by_w[0]['acc'] - by_w[1]['acc']
            sm.append('The best weight is #%d; #%d is %s lower, so it gets e<sup>%s%s</sup> ≈ %s of the best one’s share.'
                      % (by_w[0]['slot'], by_w[1]['slot'], fmt(d), MINUS, fmt(d), sci(math.exp(-d))))
        if look and k > 1 and len(parents) == 1:
            sm.append('All %d descend from #%d of merge %d, so every row takes back the same %s.' % (N, rs[0]['parent'], k - 1, fmt(rs[0]['b1'])))
        elif k > 1:
            sm.append('They descend from %d particle%s of merge %d.' % (len(parents), '' if len(parents) == 1 else 's', k - 1))
        rows = []
        for r in shown:
            cls = ['keep' if r['copies'] else 'gone'] + ['h' + t for c, t in hl if r['clade'] == c]
            cells = ['<td class="r num">%d</td>' % r['slot'],
                     '<td class="r num">%s</td>' % ('—' if r['parent'] is None else r['parent']),
                     '<td class="pair">%s</td>' % namer.pair(r['left'], r['right']),
                     '<td class="r num">%.3f <span class="rk">%s/%d</span></td>' % (r['dist'], ordinal(r['rank']), r['npairs']),
                     '<td class="r num">%s</td>' % signed(r['g1']),
                     '<td class="r num">%s</td>' % fmt(r['ll1'])]
            imag_txt = ''
            if look:
                ims = []
                for st in r['pred']:
                    same = lambda c: F(c['left'] + c['right']) == F(st['left'] + st['right'])
                    chosen = next(c for c in st['cands'] if same(c))
                    line = '%s <span class="num">%.3f</span> <span class="num">%s</span>' % (
                        namer.pair(st['left'], st['right']), chosen['dist'], signed(st['gain']))
                    others = [c for c in st['cands'] if not same(c)]
                    if others:
                        line = '<b>%s</b> <span class="tried">also tried: %s</span>' % (line, '; '.join(
                            '%s %.3f %s' % (namer.pair(c['left'], c['right']), c['dist'], signed(c['gain'])) for c in others))
                    ims.append('<div class="im">%s</div>' % line)
                imag_txt = plain(' ; '.join(ims))
                cells += ['<td>%s</td>' % (''.join(ims) or '<span class="rk">none: no merges left to imagine</span>'),
                          '<td class="r num">%s</td>' % signed(r['p1']),
                          '<td class="r num">%s</td>' % fmt(round(r['ll1'] + r['p1'], 1)),
                          '<td class="r num">%s</td>' % ('0.0' if r['b1'] == 0 else MINUS + '{:,.1f}'.format(r['b1'])),
                          '<td class="r num"><b>%s</b></td>' % fmt(r['w1'])]
            else:
                cells.append('<td class="r num"><b>%s</b></td>' % fmt(r['w1']))
            if accum:
                cells.append('<td class="r num">%s</td>' % fmt(r['acc']))
            cells += ['<td class="r num">%.1f%%</td>' % (100 * r['share']),
                      '<td class="r num cp">%s</td>' % (('×%d' % r['copies']) if r['copies'] else ('swept' if s['resampled'] else '×1'))]
            rows.append('<tr class="%s" data-pair="%s" data-imag="%s" data-kept="%d">%s</tr>' % (
                ' '.join(cls), plain(namer.pair(r['left'], r['right'])), imag_txt, 1 if r['copies'] else 0, ''.join(cells)))
        g1 = '<th colspan="2"></th><th colspan="4" class="grp">this merge: random pair, random age</th>'
        h2 = ('<th class="r">#</th><th class="r">from</th><th>merged pair</th><th class="r">distance · rank</th>'
              '<th class="r">gain</th><th class="r">log-lik now</th>')
        if look:
            g1 += '<th colspan="3" class="grp">prediction: next %s imagined merge%s, %s</th>' % (
                cfg['lookN'], '' if cfg['lookN'] == 1 else 's', 'closest pair' if cfg['m'] == 1 else 'best of the %d closest pairs' % cfg['m'])
            h2 += ('<th>imagined merges · distance · gain</th><th class="r">prediction</th><th class="r">log-lik predicted</th>'
                   '<th class="r">taken back</th><th class="r">weight</th>')
            g1 += '<th colspan="%d" class="grp">resampling</th>' % (5 if accum else 4)
        else:
            h2 += '<th class="r">weight</th>'
            g1 += '<th colspan="%d" class="grp">resampling</th>' % (4 if accum else 3)
        if accum:
            h2 += '<th class="r">accumulated</th>'
        h2 += '<th class="r">share</th><th class="r">copies</th>'
        truncated = truncated or len(shown) < len(rs)
        more = '' if len(shown) == len(rs) else '<p class="rk">Showing %d of %d particles: every survivor, then the highest weights, in weight order.</p>' % (len(shown), len(rs))
        groups = ''
        if len(shown) < len(rs):
            by = collections.defaultdict(list)
            for r in rs:
                by[F([F(r['left']), F(r['right'])])].append(r)
            gl = sorted(by.values(), key=lambda g: (-sum(r['share'] for r in g), -len(g)))
            trs = []
            for g in gl[:12]:
                r0 = max(g, key=lambda r: r['acc'])
                cls = ' '.join(['keep' if any(r['copies'] for r in g) else 'gone'] + ['h' + t for c, t in hl if r0['clade'] == c])
                trs.append('<tr class="%s"><td class="pair">%s</td><td class="r num">%d</td><td class="r num">%s</td>'
                           '<td class="r num">%.1f%%</td><td class="r num cp">%d</td></tr>' % (
                               cls, namer.pair(r0['left'], r0['right']), len(g), fmt(r0['acc']),
                               100 * sum(r['share'] for r in g), sum(r['copies'] for r in g)))
            rest = [r for g in gl[12:] for r in g]
            if rest:
                trs.append('<tr class="gone"><td>%d other pairs</td><td class="r num">%d</td><td class="r num">%s</td>'
                           '<td class="r num">%.1f%%</td><td class="r num">%d</td></tr>' % (
                               len(gl) - 12, len(rest), fmt(max(r['acc'] for r in rest)),
                               100 * sum(r['share'] for r in rest), sum(r['copies'] for r in rest)))
            groups = ('<div class="tablewrap"><table class="bymerge"><thead><tr><th>merged pair</th><th class="r">particles proposing it</th>'
                      '<th class="r">best weight</th><th class="r">share</th><th class="r">copies</th></tr></thead><tbody>%s</tbody></table></div>'
                      % ''.join(trs))
        sections.append('''
<section id="m%d">
  <h2><span class="eyebrow">%d pieces before · ESS %s of %d · %s</span>Merge %d</h2>
  <p class="sum">%s</p>%s
  <p class="rk match" aria-live="polite"></p>
  <div class="tablewrap"><table><thead><tr>%s</tr><tr>%s</tr></thead><tbody>%s</tbody></table></div>%s
</section>''' % (k, s['n'], '{:.1f}'.format(s['ess']), N, 'resampled' if s['resampled'] else 'not resampled', k,
                 ' '.join(sm), groups, g1, h2, ''.join(rows), more))

    final = [r for r in tr[-1]['particles'] if r['copies']]
    roots = collections.Counter(namer.pair(r['left'], r['right']) for r in final for _ in range(r['copies']))
    n_res = sum(s['resampled'] for s in tr)
    single = sum(1 for s in tr if s['resampled'] and sum(1 for r in s['particles'] if r['copies']) == 1)
    if look:
        title = 'lookN = %s, m = %s' % (cfg['lookN'], cfg['m'])
        meta = '%s · lookahead, pairs chosen by distance · lookN = %s · m = %s · β = %s · %d particles · seed %s' % (
            cfg['dataset'], cfg['lookN'], cfg['m'], cfg.get('beta', 1), N, cfg['seed'])
        how = '''<li><b>Merge.</b> Pick a random pair of pieces and a random age above the previous merge. The <b>gain</b> is how much the forest log-likelihood rises; <b>log-lik now</b> is the forest log-likelihood after the merge.</li>
<li><b>Predict.</b> From the new forest, imagine the next lookN merges greedily: at each, likelihood-score the m closest pairs at ages +0.01, +0.03, +0.1 and +0.3 and keep the best. The <b>prediction</b> is the sum of their gains; <b>log-lik predicted</b> = log-lik now + prediction.</li>
<li><b>Take back.</b> Subtract the prediction the particle’s parent made one merge earlier: that merge is now real and already counted in the gain.</li>
<li><b>Weight</b> = gain + β × (prediction − taken back). With β = 1 it is how much <em>log-lik predicted</em> rose since the parent.</li>'''
    else:
        title = 'no lookahead'
        meta = '%s · coalescent-original, no lookahead · %d particles · seed %s' % (cfg['dataset'], N, cfg['seed'])
        how = '''<li><b>Merge.</b> Pick a random pair of pieces and a random age above the previous merge. The <b>gain</b> is how much the forest log-likelihood rises; <b>log-lik now</b> is the forest log-likelihood after the merge.</li>
<li><b>Weight</b> = gain. There is no prediction, so nothing is taken back.</li>'''
    how += ('<li><b>Resample</b> when ESS ≤ %s × %d. Systematic resampling hands out %d copies in proportion to e<sup>weight</sup> '
            '(accumulated since the last resampling); particles with no copy are <b>swept</b>.</li>' % (RESAMPLE_FRAC, N, N))
    key = '<span><i class="k"></i>survives resampling</span><span><i></i>swept</span>' + ''.join(
        '<span><i class="h%s"></i>merges %s</span>' % (t, namer.clade(c)) for c, t in hl)
    toolbar = ('<div class="toolbar" role="search">'
               '<label for="q">Find</label><input id="q" type="search" autocomplete="off" placeholder="taxa, e.g. Tarsius Lemur">'
               '<label for="where">in</label><select id="where"><option value="pair">merged pair</option>%s'
               '<option value="row">whole row</option></select>'
               '<label class="chk"><input id="kept" type="checkbox"> survivors only</label>'
               '<label for="jump">go to</label><select id="jump">%s</select>'
               '<span id="count" class="rk" aria-live="polite"></span>%s</div>') % (
        '<option value="imag">imagined merges</option>' if look else '',
        ''.join('<option value="m%d">merge %d</option>' % (x['merge'], x['merge']) for x in tr),
        ('<span class="rk">Tables list up to %d of %s particles per merge; re-render with --max-rows %d to search them all.</span>'
         % (max_rows, '{:,}'.format(N), N)) if truncated else '')
    gen = ('<p class="key">%s</p><div class="gen">%s</div>' % (key, genealogy(tr, hl))) if N <= 60 else \
          '<p class="rk">Genealogy chart skipped: it is drawn for up to 60 particles.</p>'
    return '''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>%s trace · %s · seed %s</title>
<link rel="preconnect" href="https://fonts.googleapis.com"><link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Barlow+Semi+Condensed:wght@500;600&family=IBM+Plex+Mono:wght@400;500&family=Source+Serif+4:ital,opsz,wght@0,8..60,400;0,8..60,600;1,8..60,400&display=swap">
<style>%s</style></head><body><div class="wrap">
<header><span class="meta">%s</span><h1>%s particles, %s</h1>%s</header>
%s
<section class="prose"><h2>What each particle does at a merge</h2><ol class="how">%s</ol>
<p class="checks">Distance: share of differing sites (gaps skipped, weighted by site counts), averaged over leaf pairs; the rank is among all pairs at that merge, 1st = closest. Numbers are rounded to one decimal and each weight is shown as the sum of its rounded parts; shares use exact weights.</p></section>
<div class="facts">
  <div class="fact"><b>%d of %d merges resampled</b>%d of them kept a single particle.</div>
  <div class="fact"><b>log Z %s</b>from tl.txt.</div>
  <div class="fact"><b>Final root split</b>%s</div>
</div>
<section><h2>Who survives</h2>%s</section>
%s
</div><script>%s</script></body></html>''' % (cfg['dataset'], title, cfg['seed'], CSS, html.escape(meta), '{:,}'.format(N), title,
                           ('<p class="note">%s</p>' % note) if note else '', toolbar, how,
                           n_res, len(tr), single, fmt(logz) if logz is not None else '—',
                           '; '.join('%s ×%d' % kv for kv in roots.most_common()), gen, ''.join(sections), SEARCH_JS)


def make_html(run_dir, out_html, args):
    cfg_path = os.path.join(run_dir, 'config.json')
    if not os.path.exists(cfg_path):
        sys.exit('%s has no config.json; create the run with `run`' % run_dir)
    cfg = json.load(open(cfg_path))
    rows, counts, file_names = load_alignment(cfg['model'], cfg['dataset'])
    dm = distance_matrix(rows, counts)
    ntaxa = len(rows)
    if args.names:
        names = [x.strip() for x in (open(args.names[1:]).read() if args.names.startswith('@') else args.names).split(',')]
        if len(names) != ntaxa:
            sys.exit('--names has %d names for %d taxa' % (len(names), ntaxa))
    elif cfg['dataset'] == 'primates':
        names = PRIMATES_NAMES
    else:
        names = file_names
    primates = cfg['dataset'] == 'primates' and not args.names
    namer = Namer(ntaxa, names, PRIMATES_GROUPS if primates else [], PRIMATES_ORDER if primates else None, bool(names))
    if args.highlight is not None:
        hl_sets = []
        for h in args.highlight[:2]:
            toks = [t.strip() for t in h.split(',') if t.strip()]
            try:
                hl_sets.append([int(t) for t in toks])
            except ValueError:
                look = {n.lower(): i for i, n in enumerate(namer.names)}
                missing = [t for t in toks if t.lower() not in look]
                if missing:
                    sys.exit('--highlight: unknown taxa %s' % ', '.join(missing))
                hl_sets.append([look[t.lower()] for t in toks])
    else:
        hl_sets = PRIMATES_HIGHLIGHT if primates else []
    hl = [(F(c), t) for c, t in zip(hl_sets, 'ab')]
    tr = parse_trace(run_dir, cfg, dm)
    logz = None
    tl = os.path.join(run_dir, 'tl.txt')
    if os.path.exists(tl):
        try:
            logz = float(open(tl).readline())
        except ValueError:
            pass
    note = (open(args.note[1:]).read() if args.note.startswith('@') else args.note) if args.note else None
    page = render(tr, cfg, namer, hl, args.max_rows, logz, note)
    with open(out_html, 'w') as fh:
        fh.write(page)
    print('wrote', out_html)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter, epilog=__doc__)
    sub = ap.add_subparsers(dest='cmd')
    shared = argparse.ArgumentParser(add_help=False)
    shared.add_argument('--html', help='output HTML file (default: <run dir>/trace.html)')
    shared.add_argument('--names', help='comma-separated taxon names in row order, or @file')
    shared.add_argument('--highlight', action='append', metavar='CLADE',
                        help='clade to mark, as leaf ids or names ("0,1" or "Tarsius,Lemur"); up to two, repeatable')
    shared.add_argument('--max-rows', type=int, default=40,
                        help='rows per merge table; above this the table shows survivors and top weights, plus a by-pair summary (default 40)')
    shared.add_argument('--note', help='HTML paragraph shown under the title, or @file')
    r = sub.add_parser('run', parents=[shared], help='build the traced binary if needed, run it and write the HTML')
    r.add_argument('--model', choices=['lookahead', 'original'], default='lookahead')
    r.add_argument('--dataset', default='primates', help='driver suffix, e.g. primates, M336, data27_1949_pat')
    r.add_argument('--particles', '-N', type=int, required=True)
    r.add_argument('--lookN', type=int, help='lookahead depth (lookahead only; 99 = to the root)')
    r.add_argument('--m', type=int, help='closest pairs tried per imagined merge (lookahead only)')
    r.add_argument('--beta', type=float, default=1.0, help='prediction weight (lookahead only, default 1)')
    r.add_argument('--seed', type=int, required=True)
    r.add_argument('--out', help='run directory (default trace-runs/<dataset>-<model>-N..-s..)')
    r.add_argument('--build-dir', default=os.path.expanduser('~/.cache/coreppl-trace'))
    h = sub.add_parser('html', parents=[shared], help='write the HTML for an existing traced run directory')
    h.add_argument('run_dir')
    args = ap.parse_args()
    if args.cmd == 'run':
        if args.model == 'lookahead':
            if args.lookN is None or args.m is None:
                ap.error('--model lookahead needs --lookN and --m')
            if args.m < 1:
                ap.error('--m must be at least 1 (the trace follows the distance-guided predictor, sel = 1)')
            cfg = dict(model='lookahead', dataset=args.dataset, particles=args.particles, lookN=args.lookN, m=args.m,
                       beta=args.beta, seed=args.seed)
            tag = '%s-lookahead-N%d-L%d-m%d%s-s%d' % (args.dataset, args.particles, args.lookN, args.m,
                                                     '' if args.beta == 1.0 else '-b%g' % args.beta, args.seed)
        else:
            if args.lookN is not None or args.m is not None:
                ap.error('--lookN and --m only apply to --model lookahead')
            cfg = dict(model='original', dataset=args.dataset, particles=args.particles, seed=args.seed)
            tag = '%s-original-N%d-s%d' % (args.dataset, args.particles, args.seed)
        out = args.out or os.path.join('trace-runs', tag)
        binary = build(args.model, args.dataset, args.build_dir)
        run(binary, cfg, out)
        make_html(out, args.html or os.path.join(out, 'trace.html'), args)
    elif args.cmd == 'html':
        make_html(args.run_dir, args.html or os.path.join(args.run_dir, 'trace.html'), args)
    else:
        ap.print_help()


if __name__ == '__main__':
    main()
