#!/usr/bin/env python3
"""Read MrBayes clock-run output into the form the CorePPL models consume.

MrBayes writes two files per run: `<name>.run<k>.t` holds the sampled trees
(rooted and ultrametric under `brlenspr=clock:uniform`) and `<name>.run<k>.p`
holds one row per sample with an `LnL` column. Under `lset nst=1 rates=equal`
with `statefreqpr=fixed(equal)` that LnL is the JC69 Felsenstein likelihood
   sum_sites log( sum_x 0.25 * L_root(x) ),
which is exactly what `initWeight + sum incrW` telescopes to in every model
here (initWeight = n*L*log 0.25 cancels the leaves' total_loglikes). So a tree
from the .t file plus its LnL from the .p file is an external, independently
computed target value for the CorePPL scoring models.

Leaf ids: the CorePPL models index taxa by their row in the `data = [...]`
list, so leaf id = (MrBayes translate number) - 1. That correspondence is an
assumption about file ordering, not a fact, which is what verify_alignment is
for -- call it once per dataset before trusting any id.
"""
import re

# MrBayes/CorePPL nucleotide coding. The CorePPL leaf message
# (getLeafMessage, helper/buildTree.mc) has states 0-3 plus a single
# all-ones state 4; there is no partial-ambiguity state, so anything
# outside this table would be handled differently by the two programs.
NUC = {'A': 0, 'C': 1, 'G': 2, 'T': 3, '-': 4, 'N': 4, '?': 4}


def read_translate(t_path):
    """{number: taxon name} from the `translate` block of a .t file."""
    out, inblock = {}, False
    with open(t_path) as fh:
        for line in fh:
            s = line.strip()
            if s.startswith('translate'):
                inblock = True
                continue
            if inblock:
                m = re.match(r'^(\d+)\s+(.+?)[,;]$', s)
                if m:
                    out[int(m.group(1))] = m.group(2).strip()
                if s.endswith(';'):
                    break
    if not out:
        raise ValueError(f'no translate block in {t_path}')
    return out


def iter_trees(t_path):
    """Yield (generation, newick) for every `tree gen.N = ...;` line."""
    pat = re.compile(r'^\s*tree\s+gen\.(\d+)\s*=\s*(?:\[[^\]]*\]\s*)?(.+);\s*$')
    with open(t_path) as fh:
        for line in fh:
            m = pat.match(line)
            if m:
                yield int(m.group(1)), m.group(2).strip()


def read_lnl(p_path):
    """{generation: LnL} from a .p file (header row names the columns)."""
    out, cols = {}, None
    with open(p_path) as fh:
        for line in fh:
            if line.startswith('['):
                continue
            parts = line.rstrip('\n').split('\t')
            if cols is None:
                cols = parts
                continue
            row = dict(zip(cols, parts))
            out[int(row['Gen'])] = float(row['LnL'])
    return out


def parse_newick(s):
    """Newick -> nested (left, right, lbrlen, rbrlen) / ('leaf', label).

    Only what MrBayes emits is supported: strictly bifurcating, every child
    carrying a branch length, integer labels from the translate block.
    """
    pos = 0

    def parse_node():
        nonlocal pos
        if s[pos] == '(':
            pos += 1
            children = []
            while True:
                child = parse_node()
                children.append(child)
                if s[pos] == ',':
                    pos += 1
                    continue
                break
            if s[pos] != ')':
                raise ValueError(f'expected ) at {pos} in {s}')
            pos += 1
            if len(children) != 2:
                raise ValueError(f'node with {len(children)} children; '
                                 'only bifurcating trees are supported')
            node = ('node', children[0], children[1])
        else:
            m = re.match(r'\d+', s[pos:])
            if not m:
                raise ValueError(f'expected label at {pos} in {s}')
            pos += m.end()
            node = ('leaf', int(m.group(0)))
        brlen = 0.0
        if pos < len(s) and s[pos] == ':':
            pos += 1
            m = re.match(r'[-+0-9.eE]+', s[pos:])
            brlen = float(m.group(0))
            pos += m.end()
        return (node, brlen)

    root, _ = parse_node()
    if pos != len(s):
        raise ValueError(f'trailing input at {pos} in {s}')
    return root


def tree_to_events(newick):
    """(merges, ages, ultrametric_residual) for one MrBayes tree.

    merges is a list of (left_leaf_ids, right_leaf_ids) in ascending age
    order -- the ranked history -- and ages the matching node ages. Leaf ids
    are translate numbers minus one. Leaves sit at age 0, so a node's age is
    child age + child branch length; the two children must agree, and the
    largest disagreement seen is returned as the ultrametricity residual
    (expected ~1e-7, the precision MrBayes prints branch lengths to).
    """
    internal, resid = [], 0.0

    def walk(node):
        nonlocal resid
        kind = node[0]
        if kind == 'leaf':
            return 0.0, [node[1] - 1]
        _, (lc, lb), (rc, rb) = node
        lage, lids = walk(lc)
        rage, rids = walk(rc)
        age_l, age_r = lage + lb, rage + rb
        resid = max(resid, abs(age_l - age_r))
        age = 0.5 * (age_l + age_r)
        internal.append((age, sorted(lids), sorted(rids)))
        return age, sorted(lids + rids)

    walk(newick)
    internal.sort(key=lambda x: x[0])
    merges = [(a, b) for _, a, b in internal]
    ages = [t for t, _, _ in internal]
    return merges, ages, resid


def encode_order(merges):
    """Merge order in the scoretree models' stdin syntax.

    `left,right` per merge with `+`-joined leaf ids on each side, merges
    `|`-separated: e.g. `0,1|2,3|0+1,2+3`.
    """
    return '|'.join('%s,%s' % ('+'.join(map(str, l)), '+'.join(map(str, r)))
                    for l, r in merges)


def topology_key(merges):
    """Canonical label for the *unranked* rooted topology (order-free)."""
    return frozenset(frozenset(sorted(l + r)) for l, r in merges)


def read_nexus_matrix(nex_path):
    """[(taxon name, [state ints])] from the data block of a .nex file."""
    rows, inblock = [], False
    with open(nex_path) as fh:
        for line in fh:
            s = line.strip()
            if not inblock:
                if s.lower().startswith('matrix'):
                    inblock = True
                continue
            if s.startswith(';'):
                break
            if not s:
                continue
            name, seq = s.split(None, 1)
            seq = seq.replace(' ', '').upper()
            bad = sorted(set(seq) - set(NUC))
            if bad:
                raise ValueError(
                    f'{nex_path}: taxon {name} has residues {bad} outside '
                    'ACGT-N?; the CorePPL leaf message has no partial-'
                    'ambiguity state, so the two programs would disagree')
            rows.append((name, [NUC[c] for c in seq]))
    if not rows:
        raise ValueError(f'no matrix block in {nex_path}')
    return rows


def read_mc_data(mc_path):
    """The `data = [...]` list of an .mc dataset file, as [[int]]."""
    text = open(mc_path).read()
    # Everything between the opening bracket of `data` and the next top-level
    # binding; each remaining [...] group is one taxon row.
    body = re.split(r'^let ', text.split('let data = [', 1)[1], flags=re.M)[0]
    return [[int(x) for x in row.split(',')]
            for row in re.findall(r'\[([^\[\]]*)\]', body)]


def verify_alignment(nex_path, mc_path):
    """Assert the .nex and .mc hold the same alignment in the same order.

    Everything downstream maps leaf id to translate number minus one; this is
    the check that makes that mapping a fact rather than a hope. Returns the
    taxon names in id order.
    """
    nex = read_nexus_matrix(nex_path)
    mc = read_mc_data(mc_path)
    if len(nex) != len(mc):
        raise AssertionError(f'{len(nex)} taxa in {nex_path} vs {len(mc)} in {mc_path}')
    for i, ((name, seq), row) in enumerate(zip(nex, mc)):
        if len(seq) != len(row):
            raise AssertionError(f'taxon {i} ({name}): {len(seq)} sites in nexus '
                                 f'vs {len(row)} in {mc_path}')
        if seq != row:
            j = next(k for k in range(len(seq)) if seq[k] != row[k])
            raise AssertionError(f'taxon {i} ({name}) differs at site {j}: '
                                 f'nexus {seq[j]} vs mc {row[j]}')
    return [name for name, _ in nex]
