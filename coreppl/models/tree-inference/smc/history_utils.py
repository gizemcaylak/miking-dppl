#!/usr/bin/env python3
"""Recover tree HISTORIES (ranked clock topologies) from CorePPL and MrBayes output.

A "history" = topology + the order in which internal nodes coalesce. Two trees can
share a topology but differ in which cherry forms first; those are distinct histories.

The reason this module exists
-----------------------------
sp files written before 2026-09-14 list splits in POST-ORDER (left subtree, right
subtree, node), so the first clade on a line is the LEFT CHILD, not the first merge.
Reading that order as coalescent order silently reports left/right child placement
instead of node ranking. `collectSplits` (helper/postProcess.mc) now writes MERGE
ORDER (by node age, root last), but old result files are still post-order, so every
history here is ranked by reconstructed NODE AGE from the paired tl_*.txt file. That
works for both formats: parsing only needs each child before its parent and the
root last, which both orders satisfy.

The reconstruction is exact and self-checking: `node_ages` asserts that the left and
right paths to each internal node agree (the trees are ultrametric under the clock),
which fails loudly if the traversal replay ever drifts from postProcess.mc.
"""
import os, re, ast

__all__ = ['parse_tl_file', 'rebuild_tree', 'branch_slots', 'node_ages',
           'history_key', 'topology_key', 'load_samples',
           'parse_newick', 'clades_heights', 'mb_history_dist']

ULTRAMETRIC_TOL = 1e-8


# ── CorePPL side ───────────────────────────────────────────────────────────────
def parse_tl_file(path):
    """tl_*.txt -> list of branch-length vectors (one per particle).

    Same layout as sp_*.txt: an optional logZ header line, then one line per
    particle of "[ b1, b2, ... ] logweight".
    """
    out = []
    with open(path) as fh:
        for line in fh:
            m = re.match(r'\s*\[(.*?)\]\s+([-\d.eE+]+)', line)
            if not m:
                continue                      # logZ header or blank
            out.append([float(x) for x in m.group(1).split(',')])
    return out


def rebuild_tree(splits):
    """Split list (post-order or merge order) -> nested tree ('node', left, right, frozenset).

    Needs every child before its parent and the root last, which both sp formats give.
    collectSplits builds each split as `thisLeaves = leftLeaves ++ rightLeaves`, so
    the left child is the prefix of the leaf list that is itself an already-completed
    component (or a single leaf). That makes the split point unambiguous.
    """
    comps = {}
    for s in splits:
        for k in range(1, len(s)):
            L, R = tuple(s[:k]), tuple(s[k:])
            l_ok = L in comps or len(L) == 1
            r_ok = R in comps or len(R) == 1
            if l_ok and r_ok:
                left  = comps.get(L, ('leaf', L[0]))
                right = comps.get(R, ('leaf', R[0]))
                comps[tuple(s)] = ('node', left, right, frozenset(s))
                break
        else:
            raise ValueError(f'cannot split clade {s} into two known components')
    return comps[tuple(splits[-1])]


def branch_slots(tree):
    """Branch slots in the order tl_*.txt lists them.

    Mirrors `branchLengths` (postProcess.mc:2-11): at each node push the left branch,
    recurse left, push the right branch, recurse right. That helper accumulates with
    `cons` (prepend), so the emitted vector is the REVERSE of the visit order.
    """
    order = []

    def rec(node):
        if node[0] == 'leaf':
            return
        order.append(('L', id(node)))
        rec(node[1])
        order.append(('R', id(node)))
        rec(node[2])

    rec(tree)
    order.reverse()
    return order


def node_ages(tree, branch_lengths):
    """{frozenset(clade): age} for every internal node.

    Asserts ultrametricity: the age reached via the left child must equal the age
    reached via the right child. This is the correctness proof for the whole
    reconstruction -- if the branch-length pairing were wrong, it would not hold.
    """
    slots = branch_slots(tree)
    if len(slots) != len(branch_lengths):
        raise ValueError(f'branch count mismatch: tree has {len(slots)}, '
                         f'tl file has {len(branch_lengths)}')
    bmap = dict(zip(slots, branch_lengths))
    ages = {}

    def rec(node):
        if node[0] == 'leaf':
            return 0.0
        a_left  = rec(node[1]) + bmap[('L', id(node))]
        a_right = rec(node[2]) + bmap[('R', id(node))]
        if abs(a_left - a_right) > ULTRAMETRIC_TOL:
            raise AssertionError(f'non-ultrametric node {sorted(node[3])}: '
                                 f'{a_left!r} vs {a_right!r}')
        age = 0.5 * (a_left + a_right)
        ages[node[3]] = age
        return age

    rec(tree)
    return ages


def history_key(splits, branch_lengths):
    """Clades ranked by node age, youngest first, root last.

    Same key shape that `mb_history_dist` produces, so CorePPL and MrBayes histories
    compare directly.
    """
    ages = node_ages(rebuild_tree(splits), branch_lengths)
    return tuple(c for c, _a in sorted(ages.items(), key=lambda kv: kv[1]))


def topology_key(splits):
    """Unordered set of clades -- the history collapsed to its topology."""
    return frozenset(frozenset(s) for s in splits)


def load_samples(sp_path, tl_path=None):
    """(history_key, topology_key, log_weight) per particle in an sp/tl file pair."""
    if tl_path is None:
        d, base = os.path.split(sp_path)
        if not base.startswith('sp_'):
            raise ValueError(f'cannot infer tl path from {sp_path}')
        tl_path = os.path.join(d, 'tl_' + base[3:])

    splits_per_sample, logws = [], []
    with open(sp_path) as fh:
        for line in fh:
            m = re.match(r'\s*(\[.*\])\s+([-\d.eE+]+)', line)
            if not m:
                continue                      # logZ header or blank
            splits_per_sample.append(ast.literal_eval(m.group(1)))
            logws.append(float(m.group(2)))

    bls = parse_tl_file(tl_path)
    if len(bls) != len(splits_per_sample):
        raise ValueError(f'{sp_path}: {len(splits_per_sample)} samples but '
                         f'{len(bls)} branch-length vectors in {tl_path}')

    return [(history_key(s, b), topology_key(s), w)
            for s, b, w in zip(splits_per_sample, bls, logws)]


# ── MrBayes side ───────────────────────────────────────────────────────────────
# Generic over the number of taxa: MrBayes translate label k maps to model id k-1.
def parse_newick(s, label_map=None):
    """Newick string -> ('node', [(child, brlen), ...]) / ('leaf', model_id)."""
    s = s.strip().rstrip(';')
    pos = 0

    def clade():
        nonlocal pos
        if s[pos] == '(':
            pos += 1
            kids = []
            while True:
                child = clade()
                brlen = 0.0
                if pos < len(s) and s[pos] == ':':
                    pos += 1
                    m = re.match(r'[-0-9.eE+]+', s[pos:])
                    brlen = float(m.group(0))
                    pos += m.end()
                kids.append((child, brlen))
                if s[pos] == ',':
                    pos += 1
                    continue
                if s[pos] == ')':
                    pos += 1
                    break
            return ('node', kids)
        m = re.match(r'\d+', s[pos:])
        pos += m.end()
        lab = int(m.group(0))
        return ('leaf', label_map[lab] if label_map else lab - 1)

    return clade()


def clades_heights(tree):
    """[(frozenset ids, node height)] for every internal node (trees are ultrametric)."""
    out = []

    def rec(node):
        if node[0] == 'leaf':
            return {node[1]}, 0.0
        ids, hs = set(), []
        for child, brlen in node[1]:
            cset, ch = rec(child)
            ids |= cset
            hs.append(ch + brlen)
        h = sum(hs) / len(hs)
        out.append((frozenset(ids), h))
        return ids, h

    rec(tree)
    return out


def mb_history_dist(paths, burnin_gen, label_map=None):
    """Posterior over histories from MrBayes .t clock trees, ranked by node height."""
    counts, n = {}, 0
    for path in paths:
        with open(path) as fh:
            for line in fh:
                m = re.match(r'\s*tree gen\.(\d+)\s*=\s*(?:\[&[^\]]*\]\s*)?(\(.*)', line)
                if not m or int(m.group(1)) < burnin_gen:
                    continue
                ch = clades_heights(parse_newick(m.group(2), label_map))
                key = tuple(c for c, _h in sorted(ch, key=lambda x: x[1]))
                counts[key] = counts.get(key, 0) + 1
                n += 1
    return {k: v / n for k, v in counts.items()}, n
