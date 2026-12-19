#!/bin/bash
# Exact topology posteriors: SMC over the ages of every ranked history of the
# top three MrBayes primates topologies (screen at N = 1,000, then the histories
# within 25 nats of the best at N = 30,000, 10 repeats), and of every ranked
# history of the toy. Results: coreppl/models/tree-inference/smc/results/exact/
set -euo pipefail
cd "$(dirname "$0")/.."
E=coreppl/models/tree-inference/smc/exact_topo
mkdir -p build/exact
for ds in primates myopic_toy; do
    [ -x build/exact/forced-history-$ds ] || \
        MCORE_LIBS="${MCORE_LIBS:+$MCORE_LIBS:}coreppl=$PWD/coreppl/src" \
        cppl $E/forced-history-$ds.dppl --output build/exact/forced-history-$ds
done
python3 $E/run_exact_topo.py 1000 1
python3 $E/refine_exact_topo.py coreppl/models/tree-inference/smc/results/exact/results_N1000.json 30000 10 25
python3 $E/exact_toy.py 10000 5
