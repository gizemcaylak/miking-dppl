#!/bin/bash
# Weight traces for the challenge figures (plain SMC on primates, N = 10,000,
# 30 runs, free and with the MAP merge order fixed), then the figures.
set -euo pipefail
cd "$(dirname "$0")/../coreppl/models/tree-inference/smc"
python3 challenge/run_challenge.py
python3 challenge/make_challenge_figures.py
python3 challenge/make_tree_space_growth.py
