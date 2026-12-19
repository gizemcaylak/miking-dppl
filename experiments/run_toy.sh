#!/bin/bash
# Six-taxon myopic toy: every sampler at N = 10,000, 30 runs.
# Summary: coreppl/models/tree-inference/smc/analysis/toy_summary.py
set -euo pipefail
cd "$(dirname "$0")/.."
python3 tools/run_grid.py --experiment toy --datasets myopic_toy \
    --models coalescent-original coalescent-original-dist coalescent-original-lookahead \
             coalescent-original-lookahead-distpair --particles 10000 --repeats 30
