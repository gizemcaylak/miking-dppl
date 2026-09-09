"""Gate 4: every emitted .mc round-trips against its source NEXUS."""
import ast, glob, os, re, sys
sys.path.insert(0, 'tools')
from nexus2mc import parse_nexus, encode, hamming_counts, TREEINF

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

ok = True
for mc in sorted(glob.glob(os.path.join(TREEINF, 'data/lakner/data*.mc'))):
    base = os.path.basename(mc)
    name = base[:-3]
    nex = os.path.join(TREEINF, 'data/Lakner', name.replace('_', '-', 1) + '.nex')
    seqs, ntax, nchar = parse_nexus(nex)
    want = encode(seqs, nex)
    txt = open(mc).read()
    got = read_binding(mc, 'data')
    seqlen = int(re.search(r'let seqLength = (\d+)', txt).group(1))

    bad = []
    if got != want: bad.append('matrix != nexus re-encoding')
    if seqlen != nchar: bad.append('seqLength %d != nchar %d' % (seqlen, nchar))
    if len(got) != ntax: bad.append('%d rows != ntax %d' % (len(got), ntax))
    if any(len(r) != seqlen for r in got): bad.append('ragged rows')
    out = sorted({v for r in got for v in r} - {0, 1, 2, 3, 4})
    if out: bad.append('values outside 0..4: %s' % out)

    tri = read_binding(os.path.join(TREEINF, 'data/lakner', 'distance_%s.mc' % name),
                       'distanceMatrix')
    if tri != hamming_counts(want): bad.append('distance != recomputed Hamming counts')
    if len(tri) != ntax - 1 or any(len(r) != i + 1 for i, r in enumerate(tri)):
        bad.append('distance not lower-triangular with n-1 rows')


    print('%-14s ntax=%-3d nchar=%-5d %s'
          % (name, ntax, nchar, 'OK' if not bad else 'FAIL: ' + '; '.join(bad)))
    ok &= not bad

print('\nall %s' % ('round-trips pass' if ok else 'FAILURES'))
sys.exit(0 if ok else 1)
