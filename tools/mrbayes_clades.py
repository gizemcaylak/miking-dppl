#!/usr/bin/env python3
"""MrBayes MCMC tree samples as clades, for comparing SMC output against MrBayes.

A clade is a frozenset of 0-based data-row indices (the leaf ids CorePPL uses). Taxa are
matched to rows by name from the translate block of the .t files, so a file whose taxa
are numbered in a different order still lines up; without row names the translate
number minus one is used.

Only non-trivial clades are kept: more than one taxon and not the root.

Usage as a script prints the clades with the highest posterior probability:

  python3 tools/mrbayes_clades.py primates
"""
import collections
import glob
import os
import re
import sys

import yaml

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXPERIMENTS = os.path.join(REPO, 'experiments')
SMC = os.path.join(REPO, 'coreppl', 'models', 'tree-inference', 'smc')
BURNIN = 0.25          # the MrBayes runs use relburnin=yes burninfrac=0.25


def _norm(name):
    return re.sub(r'[\s_.]+', ' ', name).strip().lower()


def reference(dataset):
    """(reference name, references.yaml entry or {}) for a dataset, via mrbayes_stem."""
    with open(os.path.join(EXPERIMENTS, 'datasets.yaml')) as fh:
        ds = {d['name']: d for d in yaml.safe_load(fh)['datasets']}
    refs = {}
    path = os.path.join(EXPERIMENTS, 'references.yaml')
    if os.path.exists(path):
        with open(path) as fh:
            refs = yaml.safe_load(fh) or {}
    stem = ds.get(dataset, {}).get('mrbayes_stem') or (dataset[:-4] if dataset.endswith('_pat') else dataset)
    return stem, refs.get(stem) or refs.get(dataset) or {}


def data_row_names(dataset):
    """Taxon names in data-row order from the data file's `Taxa ids (row order):` comment, or None."""
    with open(os.path.join(EXPERIMENTS, 'datasets.yaml')) as fh:
        ds = {d['name']: d for d in yaml.safe_load(fh)['datasets']}
    data_mc = ds.get(dataset, {}).get('data_mc')
    if not data_mc:
        return None
    path = os.path.join(REPO, 'coreppl', 'models', 'tree-inference', 'data', data_mc)
    if not os.path.exists(path):
        return None
    with open(path) as fh:
        m = re.search(r'Taxa ids \(row order\):(.*)', fh.read(4096))
    if not m:
        return None
    pairs = sorted((int(i), n) for i, n in re.findall(r'(\d+)=(\S+)', m.group(1)))
    return [n for _, n in pairs] if [i for i, _ in pairs] == list(range(len(pairs))) else None


def mcmc_tree_files(dataset):
    """The MrBayes MCMC .t files for a dataset (both runs), or [] if there are none."""
    stem, ref = reference(dataset)
    roots = []
    if ref.get('mcmc_run'):
        roots.append(os.path.join(REPO, ref['mcmc_run']))
    roots.append(os.path.join(SMC, 'mrbayes'))
    for root in roots:
        files = sorted(glob.glob(os.path.join(root, '**', '%s_mcmc.nex.run[0-9]*.t' % stem), recursive=True))
        if files:
            return files
    return []


def read_translate(path):
    out, inblock = {}, False
    with open(path) as fh:
        for line in fh:
            s = line.strip()
            if s.startswith('translate'):
                inblock = True
                continue
            if inblock:
                m = re.match(r'^(\d+)\s+(.+?)\s*[,;]$', s)
                if m:
                    out[int(m.group(1))] = m.group(2)
                if s.endswith(';'):
                    break
    return out


def _clades_of_newick(newick, index, ntax):
    s = re.sub(r'\[[^\]]*\]', '', newick)
    s = re.sub(r':[-0-9.eE+]+', '', s)
    clades, stack = [], []
    for tok in re.findall(r'\(|\)|\d+', s):
        if tok == '(':
            stack.append([])
        elif tok == ')':
            c = stack.pop()
            clades.append(frozenset(c))
            if stack:
                stack[-1].extend(c)
        else:
            stack[-1].append(index[int(tok)])
    return frozenset(c for c in clades if 1 < len(c) < ntax)


def read_mcmc(files, names=None, burnin=BURNIN):
    """-> (samples: [frozenset of clades], clade_freq: {clade: p}, topo_freq: {topology: p}).

    `names`: data-row taxon names in row order; used to map translate numbers to rows.
    """
    samples = []
    for path in files:
        trans = read_translate(path)
        if names:
            rows = {_norm(n): i for i, n in enumerate(names)}
            missing = [t for t in trans.values() if _norm(t) not in rows]
            if missing:
                raise ValueError('%s: taxa not in the data: %s' % (path, ', '.join(missing[:5])))
            index = {k: rows[_norm(v)] for k, v in trans.items()}
        else:
            index = {k: k - 1 for k in trans}
        ntax = len(index)
        trees = []
        with open(path) as fh:
            for line in fh:
                m = re.match(r'\s*tree\s+\S+\s*=\s*(?:\[[^\]]*\]\s*)?(\(.*\));', line)
                if m:
                    trees.append(m.group(1))
        keep = trees[int(burnin * len(trees)):]
        samples.extend(_clades_of_newick(t, index, ntax) for t in keep)
    n = len(samples)
    clade_freq, topo_freq = collections.Counter(), collections.Counter()
    for cs in samples:
        topo_freq[cs] += 1
        for c in cs:
            clade_freq[c] += 1
    return (samples, {c: k / n for c, k in clade_freq.items()}, {t: k / n for t, k in topo_freq.items()})


if __name__ == '__main__':
    ds = sys.argv[1] if len(sys.argv) > 1 else 'primates'
    files = mcmc_tree_files(ds)
    if not files:
        sys.exit('no MrBayes MCMC trees found for %s' % ds)
    samples, cf, tf = read_mcmc(files, data_row_names(ds))
    print('%s: %d samples from %d file(s), %d distinct topologies, %d clades with pp > 0.5'
          % (ds, len(samples), len(files), len(tf), sum(p > 0.5 for p in cf.values())))
    for c, p in sorted(cf.items(), key=lambda kv: -kv[1])[:15]:
        print('  %.4f  %s' % (p, ','.join(map(str, sorted(c)))))
