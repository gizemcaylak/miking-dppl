#!/usr/bin/env python3
"""Convert NEXUS alignments into the CorePPL data files the smc/ models expect.

For each input alignment this writes

  data/lakner/<name>.mc            let data : [[Int]] + let seqLength : Int
  data/lakner/distance_<name>.mc   let distanceMatrix, lower triangular
  smc/mrbayes/<name>_ss.nex        MrBayes stepping-stone block
  smc/mrbayes/<name>_mcmc.nex      MrBayes MCMC block

The nucleotide encoding (A=0 C=1 G=2 T=3 U=3, gap/missing=4) and the distance
convention (raw Hamming counts that COUNT gap-vs-base as a difference) are not
guesses: `--verify` re-encodes data27-1949.nex, which is the same TreeBASE
matrix as M336, and asserts the output is byte-identical to the M336_pruned.mc
and distance_M336.mc already in the tree.
"""
import argparse
import math
import os
import re
import sys
from collections import Counter, OrderedDict

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TREEINF = os.path.join(REPO, 'coreppl', 'models', 'tree-inference')

# A=0 C=1 G=2 T/U=3; gaps and fully-uninformative symbols share state 4, which
# helper/buildTree.mc maps to the flat (1,1,1,1) leaf message.
BASE = {'A': 0, 'C': 1, 'G': 2, 'T': 3, 'U': 3}
FULLY_AMBIGUOUS = set('-?N.X')

# Partial IUPAC codes stand for a proper subset of {A,C,G,T}. getLeafMessage has
# no encoding for them, and silently folding them into state 4 would throw away
# information MrBayes keeps -- so refuse the file instead.
PARTIAL_IUPAC = {
    'R': 'A/G', 'Y': 'C/T', 'S': 'C/G', 'W': 'A/T', 'K': 'G/T', 'M': 'A/C',
    'B': 'C/G/T', 'D': 'A/G/T', 'H': 'A/C/T', 'V': 'A/C/G',
}


class NexusError(Exception):
    pass


def strip_nexus_comments(text):
    """Remove [...] comment blocks, which nest and may contain prose."""
    out, depth = [], 0
    for ch in text:
        if ch == '[':
            depth += 1
        elif ch == ']':
            if depth:
                depth -= 1
            else:
                out.append(ch)
        elif depth == 0:
            out.append(ch)
    return ''.join(out)


def parse_nexus(path):
    """-> (OrderedDict name -> sequence, declared ntax, declared nchar)."""
    with open(path, encoding='latin-1') as fh:
        raw = fh.read()
    text = strip_nexus_comments(raw.replace('\r\n', '\n').replace('\r', '\n'))

    m = re.search(r'\bntax\s*=\s*(\d+)', text, re.I)
    if not m:
        raise NexusError('%s: no ntax in DIMENSIONS' % path)
    ntax = int(m.group(1))
    m = re.search(r'\bnchar\s*=\s*(\d+)', text, re.I)
    if not m:
        raise NexusError('%s: no nchar in DIMENSIONS' % path)
    nchar = int(m.group(1))

    m = re.search(r'\bmatrix\b', text, re.I)
    if not m:
        raise NexusError('%s: no MATRIX block' % path)
    body = text[m.end():]
    end = body.find(';')
    if end < 0:
        raise NexusError('%s: unterminated MATRIX block' % path)
    body = body[:end]

    # Interleaved and non-interleaved files parse the same way: a line is
    # "<taxon> <sequence chunk>", and chunks for a taxon concatenate in order.
    seqs = OrderedDict()
    for line in body.splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) < 2:
            raise NexusError('%s: cannot split matrix line %r' % (path, line[:60]))
        name, chunk = parts[0], re.sub(r'\s+', '', parts[1])
        seqs.setdefault(name, []).append(chunk)
    seqs = OrderedDict((k, ''.join(v)) for k, v in seqs.items())

    if len(seqs) != ntax:
        raise NexusError('%s: parsed %d taxa, DIMENSIONS says ntax=%d'
                         % (path, len(seqs), ntax))
    for name, seq in seqs.items():
        if len(seq) != nchar:
            raise NexusError('%s: taxon %s has %d sites, nchar=%d'
                             % (path, name, len(seq), nchar))
    return seqs, ntax, nchar


def encode(seqs, path):
    """-> [[Int]] rows in NEXUS taxon order. Raises on partial IUPAC codes."""
    rows = []
    for name, seq in seqs.items():
        row = []
        for col, ch in enumerate(seq):
            up = ch.upper()
            if up in BASE:
                row.append(BASE[up])
            elif up in FULLY_AMBIGUOUS:
                row.append(4)
            elif up in PARTIAL_IUPAC:
                raise NexusError(
                    '%s: taxon %s column %d holds IUPAC %r (=%s). '
                    'helper/buildTree.mc has no encoding for partial ambiguity; '
                    'mapping it to state 4 would discard information MrBayes '
                    'keeps. Extend getLeafMessage before converting this file.'
                    % (path, name, col + 1, ch, PARTIAL_IUPAC[up]))
            else:
                raise NexusError('%s: taxon %s column %d holds unknown symbol %r'
                                 % (path, name, col + 1, ch))
        rows.append(row)
    return rows


def hamming_counts(rows):
    """Lower-triangular raw Hamming counts, gaps counted as ordinary symbols.

    This matches distance_primates.mc / distance_M336.mc exactly; the models'
    logProposeFun consumes `c` as a count (x = (4/3)*(c/seqLen)), not a
    proportion. Note it deliberately differs from initWeight and the lookahead
    model's pdist, both of which skip state 4.
    """
    tri = []
    for i in range(1, len(rows)):
        tri.append([float(sum(1 for a, b in zip(rows[i], rows[j]) if a != b))
                    for j in range(i)])
    return tri


def site_patterns(rows):
    """Distinct alignment columns and their multiplicities, first-seen order.

    The likelihood is a sum over columns, so identical columns can be computed
    once and weighted by how often they occur. Returns rows over the distinct
    columns plus the counts, so `sum(counts) == original seqLength`.
    """
    cols = list(zip(*rows))
    counts = Counter(cols)
    uniq = list(OrderedDict.fromkeys(cols))
    patterns = [list(r) for r in zip(*uniq)] if uniq else []
    return patterns, [counts[c] for c in uniq]


def render_pattern_mc(rows, names, title):
    """Same bindings as an uncompressed dataset, over distinct columns.

    `siteCounts` is what makes it equivalent: a driver weights every per-site
    quantity by it, so the compressed and uncompressed datasets describe the
    same alignment.
    """
    patterns, counts = site_patterns(rows)
    parts = [title] if title else []
    parts.append('let data = [\n')
    parts.append(',\n'.join('[%s]' % ', '.join(str(v) for v in r) for r in patterns))
    parts.append('\n]\n')
    parts.append('let seqLength = %d\n' % len(counts))
    parts.append('let siteCounts = [%s]' % ', '.join(str(c) for c in counts))
    return ''.join(parts)


def render_data_mc(rows, seq_length, names, title):
    """Shape B, formatted exactly like data/M336_pruned.mc (no trailing newline)."""
    parts = []
    if title:
        parts.append(title)
    parts.append('let data = [\n')
    parts.append(',\n'.join('[%s]' % ', '.join(str(v) for v in r) for r in rows))
    parts.append('\n]\n')
    parts.append('let seqLength = %d' % seq_length)
    return ''.join(parts)


def render_distance_mc(tri):
    lines = ['  [%s]' % ', '.join('%.1f' % v for v in row) for row in tri]
    return 'let distanceMatrix = [\n' + ',\n'.join(lines) + '\n]\n'


def treeage_prior(ntax):
    """MrBayes treeagepr for a root age that is Erlang(n-1, rate 10).

    Matches the hand-written blocks exactly: n=4 -> (0.3, 0.1732051),
    n=6 -> (0.5, 0.2236068), n=12 -> (1.1, 0.3316625).
    """
    mean = (ntax - 1) / 10.0
    sd = math.sqrt(ntax - 1) / 10.0
    return '%s,%s' % (_trim(mean), _trim(sd))


def _trim(x):
    s = '%.7f' % x
    s = s.rstrip('0').rstrip('.')
    return s if s else '0'


MB_COMMON = """    set autoclose=yes nowarnings=yes;
    lset nst=1 rates=equal;
    prset brlenspr=clock:uniform;
    prset treeagepr=gamma({prior});
    prset statefreqpr=fixed(equal);
    set usebeagle=no;
"""


# state -> character for the MrBayes matrix. State 4 covers gap, missing and N
# alike, and `?` is what MrBayes reads as fully missing, matching
# getLeafMessage's flat (1,1,1,1) leaf message exactly.
STATE_CHAR = {0: 'A', 1: 'C', 2: 'G', 3: 'T', 4: '?'}


def render_mrbayes(seqs, rows, ntax, nchar, kind):
    """MrBayes block built from the *encoded* rows, not the source characters.

    The .mc and the .nex have to describe the same alignment or the logZ
    comparison is meaningless. Round-tripping through the integer encoding
    normalises away everything that varies between the source files -- mixed
    case, and `-` vs `?` vs `N` vs `.` as the missing symbol -- so both sides
    see one alignment over {A,C,G,T,?}.
    """
    width = max(len(n) for n in seqs) + 2
    matrix = ''.join(
        '        %s%s\n' % (name.ljust(width), ''.join(STATE_CHAR[v] for v in row))
        for name, row in zip(seqs, rows))
    prior = treeage_prior(ntax)
    if kind == 'ss':
        run = '    ss ngen=1000000 samplefreq=1 nruns=1 nchains=1;\n    sump;\n'
    else:
        run = ('    mcmc ngen=10000000 samplefreq=1000 printfreq=50000 nruns=2 '
               'nchains=4 relburnin=yes burninfrac=0.25;\n'
               '    sumt conformat=simple;\n    sump;\n')
    return (
        '#NEXUS\n\nbegin data;\n'
        '    dimensions ntax=%d nchar=%d;\n'
        '    format datatype=dna interleave=no gap=- missing=?;\n'
        '    matrix\n%s    ;\nend;\n\n'
        'begin mrbayes;\n%s%send;\n'
        % (ntax, nchar, matrix, MB_COMMON.format(prior=prior), run))


def convert(nex_path, name, outdir, mbdir, write=True):
    seqs, ntax, nchar = parse_nexus(nex_path)
    rows = encode(seqs, nex_path)
    tri = hamming_counts(rows)

    title = ('-- %s, converted from %s by tools/nexus2mc.py.\n'
             '-- Taxa ids (row order): %s\n'
             % (name, os.path.basename(nex_path),
                ' '.join('%d=%s' % (i, n) for i, n in enumerate(seqs))))
    ptitle = ('-- %s, site-pattern compressed from %s by tools/nexus2mc.py.\n'
              '-- Distinct alignment columns only; siteCounts holds how many\n'
              '-- columns each stands for, and sums to the original %d.\n'
              '-- Taxa ids (row order): %s\n'
              % (name, os.path.basename(nex_path), nchar,
                 ' '.join('%d=%s' % (i, n) for i, n in enumerate(seqs))))
    artifacts = {
        os.path.join(outdir, '%s.mc' % name):
            render_data_mc(rows, nchar, list(seqs), title),
        os.path.join(outdir, '%s_pat.mc' % name):
            render_pattern_mc(rows, list(seqs), ptitle),
        os.path.join(outdir, 'distance_%s.mc' % name):
            render_distance_mc(tri),
        os.path.join(mbdir, '%s_ss.nex' % name):
            render_mrbayes(seqs, rows, ntax, nchar, 'ss'),
        os.path.join(mbdir, '%s_mcmc.nex' % name):
            render_mrbayes(seqs, rows, ntax, nchar, 'mcmc'),
    }
    if write:
        for path, text in artifacts.items():
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, 'w') as fh:
                fh.write(text)
    return dict(name=name, ntax=ntax, nchar=nchar,
                rows=rows, artifacts=artifacts, names=list(seqs))


def verify():
    """data27-1949.nex is the M336 matrix: the converter must reproduce it exactly."""
    nex = os.path.join(TREEINF, 'data', 'Lakner', 'data27-1949.nex')
    seqs, ntax, nchar = parse_nexus(nex)
    rows = encode(seqs, nex)
    ok = True

    got = render_data_mc(rows, nchar, list(seqs), title=None)
    want = open(os.path.join(TREEINF, 'data', 'M336_pruned.mc')).read()
    if got == want:
        print('  OK   data matrix == data/M336_pruned.mc (%d taxa x %d sites)'
              % (ntax, nchar))
    else:
        ok = False
        print('  FAIL data matrix != data/M336_pruned.mc')
        _first_diff(got, want)

    got = render_distance_mc(hamming_counts(rows))
    want = open(os.path.join(TREEINF, 'data', 'distance_M336.mc')).read()
    if got == want:
        print('  OK   distance matrix == data/distance_M336.mc')
    else:
        ok = False
        print('  FAIL distance matrix != data/distance_M336.mc')
        _first_diff(got, want)

    for n, expect in ((4, '0.3,0.1732051'), (6, '0.5,0.2236068'),
                      (12, '1.1,0.3316625')):
        got = treeage_prior(n)
        flag = 'OK  ' if got == expect else 'FAIL'
        ok &= got == expect
        print('  %s treeagepr n=%-3d -> gamma(%s)%s'
              % (flag, n, got, '' if got == expect else ' expected %s' % expect))
    return ok


def _first_diff(got, want):
    for i, (a, b) in enumerate(zip(got, want)):
        if a != b:
            print('       first difference at byte %d: got %r want %r' % (i, a, b))
            print('       context got:  %r' % got[max(0, i - 40):i + 20])
            print('       context want: %r' % want[max(0, i - 40):i + 20])
            return
    print('       lengths differ: got %d want %d' % (len(got), len(want)))


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('nexus', nargs='*', help='NEXUS files to convert')
    ap.add_argument('--verify', action='store_true',
                    help='check the M336 round-trip and the treeagepr formula, then exit')
    ap.add_argument('--outdir', default=os.path.join(TREEINF, 'data', 'lakner'))
    ap.add_argument('--mbdir', default=os.path.join(TREEINF, 'smc', 'mrbayes'))
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()

    if args.verify:
        print('Verifying converter against the known-good M336 encoding:')
        sys.exit(0 if verify() else 1)

    if not args.nexus:
        ap.error('no NEXUS files given (use --verify to self-check)')

    failed = []
    for nex in args.nexus:
        name = os.path.splitext(os.path.basename(nex))[0].replace('-', '_')
        try:
            info = convert(nex, name, args.outdir, args.mbdir, write=not args.dry_run)
        except NexusError as exc:
            failed.append((nex, exc))
            print('SKIP %s\n     %s' % (os.path.basename(nex), exc))
            continue
        npat = len(site_patterns(info['rows'])[1])
        print('%-16s ntax=%-3d nchar=%-5d patterns=%-5d (%.0f%%)'
              % (name, info['ntax'], info['nchar'], npat,
                 100.0 * npat / info['nchar']))
    if failed:
        print('\n%d file(s) not converted.' % len(failed))
        sys.exit(1)


if __name__ == '__main__':
    main()
