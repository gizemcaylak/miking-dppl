#!/usr/bin/env python3
"""Render smc/benchmarks/<model>-<dataset>.mc from templates + the manifests.

The thin benchmark drivers differ from each other in exactly their data
`include` lines -- everything else (the JC Q-matrix, buildForest, the
initWeight fold, the stdin protocol) is duplicated verbatim. This generator
owns them so that adding a dataset is a manifest entry rather than a directory
of copy-pasted files.

Output goes to smc/benchmarks/ flat, under today's exact filenames, so the
`include "../../data/` prefixes stay valid and every existing runner and figure
script keeps working untouched.

  --check   render every driver that already exists on disk and assert
            byte-identity, without writing anything. If the templates cannot
            reproduce the current files exactly, the templates are wrong.

A model can set `check: output` in models.yaml when its source cannot match by
construction; such drivers are reported separately and verified by running them
under a fixed PPL_SEED instead. The lookahead family needed this only while its
library was being hoisted into smc/models/ -- a change to that library is
invisible to these drivers, so verify one with tools/verify_lookahead.sh.
"""
import argparse
import os
import sys

import yaml

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TREEINF = os.path.join(REPO, 'coreppl', 'models', 'tree-inference')
BENCH = os.path.join(TREEINF, 'smc', 'benchmarks')
TEMPLATES = os.path.join(REPO, 'tools', 'templates')
EXPERIMENTS = os.path.join(REPO, 'experiments')

PLACEHOLDER = '{{DATA_INCLUDES}}'
SITE_COUNTS = '{{SITE_COUNTS}}'

# A site-compressed dataset carries `siteCounts` in its own .mc file; an
# uncompressed one has none, so the driver defines the all-ones vector that
# makes the weighted and unweighted forms coincide.
UNCOMPRESSED_COUNTS = 'let siteCounts : [Int] = create seqLength (lam. 1) in'
COMPRESSED_COUNTS = '-- siteCounts comes from the site-compressed data file above.'


def load_manifests():
    with open(os.path.join(EXPERIMENTS, 'datasets.yaml')) as fh:
        datasets = yaml.safe_load(fh)['datasets']
    with open(os.path.join(EXPERIMENTS, 'models.yaml')) as fh:
        models = yaml.safe_load(fh)['models']
    return datasets, models


def render(model, dataset):
    """-> driver source, or None if the pair is not buildable."""
    if model.get('needs_distance') and not dataset.get('distance_mc'):
        return None
    with open(os.path.join(TEMPLATES, '%s.dppl.tmpl' % model['template'])) as fh:
        tmpl = fh.read()
    includes = ['include "../../data/%s"' % dataset['data_mc']]
    if model.get('needs_distance'):
        includes.append('include "../../data/%s"' % dataset['distance_mc'])
    src = tmpl.replace(PLACEHOLDER, '\n'.join(includes))
    return src.replace(SITE_COUNTS, COMPRESSED_COUNTS if dataset.get('compressed')
                       else UNCOMPRESSED_COUNTS)


def in_scope(model, dataset):
    if model['name'] in (dataset.get('exclude_models') or []):
        return False
    only = dataset.get('only_models')
    if only is not None:
        return model['name'] in only
    if model.get('scope') == 'legacy' and not dataset.get('legacy'):
        return False
    return True


def main():
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--check', action='store_true',
                    help='verify existing drivers reproduce byte-for-byte; write nothing')
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()

    datasets, models = load_manifests()

    if args.check:
        checked = failed = 0
        skipped = []
        handwritten = []
        for model in models:
            for dataset in datasets:
                path = os.path.join(BENCH, '%s-%s.dppl' % (model['name'], dataset['name']))
                if not os.path.exists(path):
                    continue
                if not in_scope(model, dataset):
                    handwritten.append(os.path.basename(path))
                    continue
                if model.get('check') == 'output':
                    skipped.append(os.path.basename(path))
                    continue
                want = open(path).read()
                got = render(model, dataset)
                checked += 1
                if got != want:
                    failed += 1
                    print('  FAIL %s' % os.path.basename(path))
                    for i, (a, b) in enumerate(zip(got or '', want)):
                        if a != b:
                            print('       byte %d: rendered %r, on disk %r' % (i, a, b))
                            break
                    else:
                        print('       length differs: rendered %d, on disk %d'
                              % (len(got or ''), len(want)))
        print('  %d/%d existing drivers reproduce byte-for-byte'
              % (checked - failed, checked))
        if skipped:
            print('  %d verified by output identity instead, not source: %s'
                  % (len(skipped), ', '.join(sorted(skipped))))
        if handwritten:
            print('  %d hand-written, not owned by the generator: %s'
                  % (len(handwritten), ', '.join(sorted(handwritten))))
        return 1 if failed else 0

    written = unchanged = 0
    for model in models:
        for dataset in datasets:
            if not dataset.get('generate') or not in_scope(model, dataset):
                continue
            src = render(model, dataset)
            if src is None:
                continue
            path = os.path.join(BENCH, '%s-%s.dppl' % (model['name'], dataset['name']))
            if os.path.exists(path) and open(path).read() == src:
                unchanged += 1
                continue
            if not args.dry_run:
                with open(path, 'w') as fh:
                    fh.write(src)
            written += 1
            print('  %s %s' % ('would write' if args.dry_run else 'wrote',
                               os.path.basename(path)))
    print('  %d written, %d already current' % (written, unchanged))
    return 0


if __name__ == '__main__':
    sys.exit(main())
