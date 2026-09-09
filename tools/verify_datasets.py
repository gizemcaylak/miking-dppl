"""Gate 4: every emitted .mc round-trips against its source NEXUS.

Two shapes are checked:

  <name>.mc       the full alignment -- must equal the NEXUS re-encoded, and
                  distance_<name>.mc must equal the Hamming counts recomputed
                  from it.
  <name>_pat.mc   the site-pattern compressed form -- its columns expanded by
                  `siteCounts` must be the same *multiset* of columns as the
                  full alignment. Column order is deliberately not checked:
                  compression is only ever consumed as a weighted sum over
                  sites, which is order-independent.
"""
import ast, collections, glob, os, re, sys
sys.path.insert(0, 'tools')
from nexus2mc import parse_nexus, encode, hamming_counts, TREEINF

LAKNER = os.path.join(TREEINF, 'data/lakner')


def read_binding(path, name):
    txt = open(path).read()
    m = re.search(r'let %s\s*=\s*(\[)' % name, txt)
    i = m.start(1); depth = 0
    for j in range(i, len(txt)):
        if txt[j] == '[': depth += 1
        elif txt[j] == ']':
            depth -= 1
            if depth == 0: return ast.literal_eval(txt[i:j+1])
    raise ValueError('unterminated list for %s in %s' % (name, path))


def seqlength(path):
    return int(re.search(r'let seqLength = (\d+)', open(path).read()).group(1))


def check_full(name, mc, want, ntax, nchar):
    bad = []
    got = read_binding(mc, 'data')
    seqlen = seqlength(mc)
    if got != want: bad.append('matrix != nexus re-encoding')
    if seqlen != nchar: bad.append('seqLength %d != nchar %d' % (seqlen, nchar))
    if len(got) != ntax: bad.append('%d rows != ntax %d' % (len(got), ntax))
    if any(len(r) != seqlen for r in got): bad.append('ragged rows')
    out = sorted({v for r in got for v in r} - {0, 1, 2, 3, 4})
    if out: bad.append('values outside 0..4: %s' % out)

    tri = read_binding(os.path.join(LAKNER, 'distance_%s.mc' % name), 'distanceMatrix')
    if tri != hamming_counts(want): bad.append('distance != recomputed Hamming counts')
    if len(tri) != ntax - 1 or any(len(r) != i + 1 for i, r in enumerate(tri)):
        bad.append('distance not lower-triangular with n-1 rows')
    return bad, 'ntax=%-3d nchar=%-5d' % (ntax, nchar)


def check_patterns(name, mc, want, ntax, nchar):
    bad = []
    got = read_binding(mc, 'data')
    counts = read_binding(mc, 'siteCounts')
    npat = seqlength(mc)
    if len(got) != ntax: bad.append('%d rows != ntax %d' % (len(got), ntax))
    if any(len(r) != npat for r in got): bad.append('ragged rows')
    if len(counts) != npat:
        bad.append('%d siteCounts != seqLength %d' % (len(counts), npat))
    if sum(counts) != nchar:
        bad.append('siteCounts sum to %d, alignment is %d columns' % (sum(counts), nchar))
    if any(c < 1 for c in counts): bad.append('non-positive multiplicity')
    if not bad:
        cols = list(zip(*got))
        if len(set(cols)) != npat: bad.append('patterns are not distinct')
        expanded = collections.Counter()
        for col, c in zip(cols, counts):
            expanded[col] += c
        if expanded != collections.Counter(zip(*want)):
            bad.append('expanded patterns != alignment column multiset')
    return bad, 'ntax=%-3d %d/%d patterns' % (ntax, npat, nchar)


ok = True
for mc in sorted(glob.glob(os.path.join(LAKNER, 'data*.mc'))):
    name = os.path.basename(mc)[:-3]
    stem = name[:-4] if name.endswith('_pat') else name
    nex = os.path.join(TREEINF, 'data/Lakner', stem.replace('_', '-', 1) + '.nex')
    seqs, ntax, nchar = parse_nexus(nex)
    want = encode(seqs, nex)
    check = check_patterns if name.endswith('_pat') else check_full
    bad, shape = check(stem, mc, want, ntax, nchar)
    print('%-20s %-22s %s' % (name, shape, 'OK' if not bad else 'FAIL: ' + '; '.join(bad)))
    ok &= not bad

print('\nall %s' % ('round-trips pass' if ok else 'FAILURES'))
sys.exit(0 if ok else 1)
