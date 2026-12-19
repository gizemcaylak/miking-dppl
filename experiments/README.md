# Rollout-lookahead SMC for coalescent tree inference

Sequential Monte Carlo for clock trees under the coalescent prior (uniform ranked
histories, Exponential(10) waiting times) and the JC69 likelihood, written in
CorePPL. Particles build a tree by merging two roots at a time. The method adds two
things to plain bootstrap SMC:

- a **distance-informed pair proposal**: the pair to merge is drawn from the
  pairwise distances, mixed with a uniform share ε = 0.1, and importance-corrected
  back to the uniform prior;
- a **rollout lookahead** ψ in the resampling weight: a greedy rollout scores the
  next `lookN` merges, enumerating every merge order once at most `exh` roots
  remain. The ψ terms telescope, so the log Z estimate stays unbiased.

The results are compared against MrBayes on a 12-taxon primates alignment, a
six-taxon toy dataset built to show the myopia problem, and eight datasets from
Lakner et al. (2008).

## Setup

The models use two stdlib externals that upstream Miking does not have yet. Build
Miking from the branch that adds them, into a private prefix:

```bash
git clone -b smc-externals https://github.com/gizemcaylak/miking.git
cd miking
make install prefix=$HOME/.local/miking-smc ocamllibdir=$HOME/.local/miking-smc/ocamllib
cat > $HOME/.local/miking-smc/env.sh <<'ENV'
export PATH=$HOME/.local/miking-smc/bin:$PATH
export OCAMLPATH=$HOME/.local/miking-smc/ocamllib${OCAMLPATH:+:$OCAMLPATH}
export MCORE_LIBS=stdlib=$HOME/.local/miking-smc/lib/mcore/stdlib
ENV
source $HOME/.local/miking-smc/env.sh
cd ../miking-dppl     # this repository, branch smc-paper
make install BIN_PATH=$HOME/.local/miking-smc/bin SRC_PATH=$HOME/.local/miking-smc/lib/mcore/coreppl
```

Run `source ~/.local/miking-smc/env.sh` in every shell before using the tools below.
A stock Miking fails with `No implementation for external externalExtArrSumLogFloat64`.

Other requirements:
- Python 3 with `numpy`, `pyyaml` and `matplotlib`;
- MrBayes (`mb`) for the reference runs;
- Java, plus the PosetSMC jar, for the PosetSMC comparison (see `run_posetsmc.py`).

## Layout

```
coreppl/models/tree-inference/
  data/                    alignments and pairwise distances (primates, myopic toy, lakner/)
  helper/                  tree type, likelihood (mergeEval), pair proposal, output
  smc/models/              the four samplers (below)
  smc/benchmarks/          generated drivers, one per (sampler, dataset); not tracked
  smc/challenge/           weight traces and figures for the challenges section
  smc/exact_topo/          exact topology posteriors (primates top 3, toy)
  smc/analysis/            Lakner weight diagnostics, toy summary
  smc/posetsmc/            driver for the PosetSMC comparison
  smc/mrbayes/             MrBayes inputs; the primates MCMC sample used by the figures
  smc/make_*.py            paper figures and tables
experiments/               manifests (datasets, samplers, MrBayes references), run scripts
tools/                     run_grid.py, gen_benchmarks.py, run_mrbayes.py, templates
```

## Samplers

| model | pair | lookahead |
|---|---|---|
| `coalescent-original` | uniform | none (plain SMC) |
| `coalescent-original-dist` | distance proposal | none |
| `coalescent-original-lookahead` | uniform | rollout |
| `coalescent-original-lookahead-distpair` | distance proposal | rollout (the method) |

All four compute a merge with the same `mergeEval` (`helper/buildTree.mc`), so their
run times are comparable. The lookahead settings and their defaults are in
`experiments/models.yaml`:

| setting | default | meaning |
|---|---|---|
| `lookN` | 3 | rollout horizon in merges (99 = to the root) |
| `beta` | 1.0 | weight on ψ |
| `m` | 3 | closest pairs scored per imagined merge |
| `exh` | 4 | enumerate every merge order once ≤ `exh` roots remain |
| `eps` | 0.1 | uniform share of the pair proposal (distpair only) |
| `ages` | 0 | 1 = rollout ages scaled to the pair's JC distance |
| `cache` | 0 | 1 = share ψ across particles from the same parent forest |

The rollout to the root that is used on the Lakner datasets is
`--set lookN=99 ages=1 cache=1`.

## Running

`tools/run_grid.py` generates the drivers, compiles them (binaries are content-hashed
in `build/bench/`) and runs a (dataset × sampler × N × seed) grid:

```bash
python3 tools/run_grid.py --experiment test --datasets primates \
    --models coalescent-original-lookahead-distpair --particles 1000 --repeats 3
```

Output goes to `coreppl/models/tree-inference/smc/results/<experiment>/`: one
directory per run with `tl.txt` (log Z on the first line, then the tree samples),
`sp.txt` (splits), `steps.txt` (per-particle weights at every step, lookahead
samplers only) and `meta.json`, plus `runs.csv` for the whole experiment. A run whose
`meta.json` exists is skipped, so re-running a command resumes it. Every run sets
`PPL_SEED`, so a run can be reproduced exactly. The worker pool is sized by memory;
`--workers 1` runs one at a time, which is how the timings are measured.

The paper's experiments, each a script in `experiments/`:

| script | what it runs |
|---|---|
| `run_primates.sh` | all samplers, N = 300 … 30,000, 30 runs; timing (2 runs, serial); PosetSMC; MrBayes stepping-stone |
| `run_toy.sh` | all samplers on the myopic toy, N = 10,000, 30 runs |
| `run_exact.sh` | exact topology posteriors for primates and the toy |
| `run_challenge.sh` | weight traces of plain SMC (free and with the MAP order fixed) and the challenge figures |
| `run_lakner.sh` | plain SMC and the method on the Lakner datasets, the rollout to the root with the cache, MrBayes |

The full set takes days; plain SMC at N = 100,000 needs about 7 GB per run.

## Figures and tables

Run from `coreppl/models/tree-inference/smc/`; outputs go to `figures/`.

| script | output |
|---|---|
| `make_results_figures.py` | log Z panels, log Z vs time, splits, tree length, node ages; log Z, topology and cost tables |
| `make_reference_figure.py` | primates alignment, MrBayes posterior trees, MrBayes log Z vs run length |
| `make_logz_vs_n.py` | plain-SMC log Z against N |
| `make_collapse_trees.py` | the MAP history and the history plain SMC collapses to |
| `make_rollout_figure.py` | the rollout illustration |
| `challenge/make_challenge_figures.py` | ESS per merge event; surviving-particle weights |
| `challenge/make_tree_space_growth.py` | size of tree space against the number of taxa |
| `make_lakner_table.py` | Lakner: gap to MrBayes per dataset and sampler (LaTeX table) |
| `analysis/toy_summary.py` | toy: probability of the MAP topology and log Z per sampler |
| `analysis/lakner_steps.py` | Lakner: ESS and weight spread per step |
