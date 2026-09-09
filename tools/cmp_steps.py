#!/usr/bin/env python3
"""Compare two lookahead steps.txt traces numerically.

steps.txt records one line per merge:

    [STEP] n=<forest size> raw=<incr log-weight> psi=<predictor> applied=<total>

The floats are printed to 12 significant digits, so a change that only
reassociates a summation -- a fused kernel, per-site weights, a different
reduction order -- moves the last digit on some lines while sampling exactly
the same trees. `cmp` calls that a failure; it is not one. What *would* be a
failure is a different number of records, a different sequence of forest sizes
(the particles took different paths), or a value that moved by more than
floating-point noise. This checks those three things.
"""
import argparse, re, sys

REC = re.compile(r'\[STEP\] n=(\d+) raw=(\S+) psi=(\S+) applied=(\S+)')
FIELDS = ('raw', 'psi', 'applied')


def load(path):
    out = []
    for lineno, line in enumerate(open(path), 1):
        m = REC.match(line)
        if m:
            out.append((lineno, int(m.group(1)),
                        tuple(float(m.group(i)) for i in (2, 3, 4))))
        elif line.strip():
            out.append((lineno, None, line.rstrip('\n')))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('ref'); ap.add_argument('new')
    ap.add_argument('--tol', type=float, default=1e-9,
                    help='max relative difference per value (default 1e-9)')
    ap.add_argument('--label', default='steps')
    args = ap.parse_args()

    a, b = load(args.ref), load(args.new)
    name = '%s/steps.txt' % args.label
    if len(a) != len(b):
        print('  FAIL %s: %d records vs %d' % (name, len(a), len(b)))
        return 1

    worst = [0.0] * 3
    worst_line = 0
    moved = 0
    for (la, na, va), (_, nb, vb) in zip(a, b):
        if na != nb or (na is None and va != vb):
            print('  FAIL %s: record %d diverges (%r vs %r)' % (name, la, va, vb))
            return 1
        if na is None:
            continue
        line_moved = False
        for k, (x, y) in enumerate(zip(va, vb)):
            rel = abs(x - y) / max(abs(x), abs(y), 1e-300)
            if rel > worst[k]:
                worst[k] = rel
                worst_line = la
            if rel > 0.0:
                line_moved = True
        moved += line_moved

    hi = max(worst)
    detail = ', '.join('%s=%.2e' % (f, w) for f, w in zip(FIELDS, worst))
    if hi > args.tol:
        print('  FAIL %s: %d/%d lines moved, max rel diff %.3e > tol %.1e '
              '(line %d; %s)' % (name, moved, len(a), hi, args.tol, worst_line, detail))
        return 1
    if moved:
        print('  OK   %s: %d/%d lines moved in the last printed digits, '
              'max rel diff %.2e (%s)' % (name, moved, len(a), hi, detail))
    else:
        print('  OK   %s identical' % name)
    return 0


if __name__ == '__main__':
    sys.exit(main())
