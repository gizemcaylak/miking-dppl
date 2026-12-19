#!/bin/bash
# Primates: log Z and posterior for every sampler and N (30 runs), serial timing
# (2 runs), PosetSMC, and the MrBayes stepping-stone reference.
# Figures: coreppl/models/tree-inference/smc/make_results_figures.py
set -euo pipefail
cd "$(dirname "$0")/.."
SAMPLERS="coalescent-original coalescent-original-dist coalescent-original-lookahead coalescent-original-lookahead-distpair"
NS="300 1000 3000 10000 30000"
SMC=coreppl/models/tree-inference/smc

python3 tools/run_grid.py --experiment primates --datasets primates \
    --models $SAMPLERS --particles $NS --repeats 30

# Timing: one run at a time, nothing else on the machine.
python3 tools/run_grid.py --experiment primates-timing --datasets primates \
    --models $SAMPLERS --particles $NS --repeats 2 --workers 1

python3 $SMC/run_posetsmc.py --experiment posetsmc --particles $NS --repeats 30
python3 $SMC/run_posetsmc.py --experiment posetsmc-timing --particles $NS --repeats 2

# MrBayes stepping-stone, 30 replicates per run length (the reference is ngen = 1e6).
python3 tools/run_mrbayes.py --datasets primates --kind ss --repeats 30 \
    --ngen 10000 30000 100000 300000 1000000 --experiment mrbayes-ss
