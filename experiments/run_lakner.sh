#!/bin/bash
# Lakner et al. (2008) datasets: plain SMC and the method (lookN = 3), and the
# method with the rollout to the root, data-scaled ages and the psi cache.
# Gaps to MrBayes: experiments/references.yaml; weight diagnostics:
# coreppl/models/tree-inference/smc/analysis/lakner_steps.py
set -euo pipefail
cd "$(dirname "$0")/.."
LAKNER="data27_1949 data29_2520 data36_1812 data41_1137 data50_1133 data50_378 data59_1824 data64_1008"
METHOD=coalescent-original-lookahead-distpair
ROOT_CACHE="lookN=99 ages=1 cache=1"

python3 tools/run_grid.py --experiment lakner-1k --datasets $LAKNER \
    --models coalescent-original $METHOD --particles 1000 --repeats 30
python3 tools/run_grid.py --experiment lakner-10k --datasets data29_2520 data36_1812 data50_378 data59_1824 \
    --models $METHOD --particles 10000 --repeats 30
# about 7 GB per run
python3 tools/run_grid.py --experiment lakner-plain-100k --datasets $LAKNER \
    --models coalescent-original --particles 100000 --repeats 30 --rss-estimate-mb 9000

python3 tools/run_grid.py --experiment lakner-root-cache-1k --datasets $LAKNER \
    --models $METHOD --particles 1000 --repeats 30 --set $ROOT_CACHE
python3 tools/run_grid.py --experiment data27-root-cache-10k --datasets data27_1949 \
    --models $METHOD --particles 10000 --repeats 3 --set $ROOT_CACHE

# MrBayes references (stepping-stone, 5 replicates; MCMC for the posterior sample).
python3 tools/run_mrbayes.py --datasets $LAKNER --kind both --repeats 5
