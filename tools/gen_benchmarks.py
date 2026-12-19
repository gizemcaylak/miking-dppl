#!/usr/bin/env python3
"""Render the benchmark drivers from tools/templates and the manifests.

A driver is a template with the dataset's include lines filled in; it is
written to coreppl/models/tree-inference/smc/benchmarks/<model>-<dataset>.dppl.
run_grid.py calls this before compiling, so it rarely needs to be run by hand.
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

# A site-compressed dataset defines `siteCounts` in its data file; otherwise
# every column counts once.
UNCOMPRESSED_COUNTS = 'let siteCounts : [Int] = create seqLength (lam. 1) in'
COMPRESSED_COUNTS = '-- siteCounts comes from the site-compressed data file above.'


def load_manifests():
    with open(os.path.join(EXPERIMENTS, 'datasets.yaml')) as fh:
        datasets = yaml.safe_load(fh)['datasets']
    with open(os.path.join(EXPERIMENTS, 'models.yaml')) as fh:
        models = yaml.safe_load(fh)['models']
    return datasets, models


def render(model, dataset):
    """Driver source, or None if the dataset lacks what the model needs."""
    if model.get('needs_distance') and not dataset.get('distance_mc'):
        return None
    with open(os.path.join(TEMPLATES, '%s.dppl.tmpl' % model['template'])) as fh:
        tmpl = fh.read()
    includes = ['include "../../data/%s"' % dataset['data_mc']]
    if model.get('needs_distance'):
        includes.append('include "../../data/%s"' % dataset['distance_mc'])
    src = tmpl.replace('{{DATA_INCLUDES}}', '\n'.join(includes))
    return src.replace('{{SITE_COUNTS}}', COMPRESSED_COUNTS if dataset.get('compressed')
                       else UNCOMPRESSED_COUNTS)


def generate(verbose=True):
    datasets, models = load_manifests()
    os.makedirs(BENCH, exist_ok=True)
    written = 0
    for model in models:
        for dataset in datasets:
            src = render(model, dataset)
            if src is None:
                continue
            path = os.path.join(BENCH, '%s-%s.dppl' % (model['name'], dataset['name']))
            if os.path.exists(path) and open(path).read() == src:
                continue
            with open(path, 'w') as fh:
                fh.write(src)
            written += 1
            if verbose:
                print('  wrote %s' % os.path.relpath(path, REPO))
    return written


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    print('  %d drivers written' % generate())
    return 0


if __name__ == '__main__':
    sys.exit(main())
