# Coalescent SMC experiments (primates)

SMC tree inference with the original coalescent model and its distance and
lookahead variants, compared against MrBayes on the primates alignment
(12 taxa, 898 sites).

## Requirements

The models call two stdlib externals that upstream Miking does not have yet,
`extArrSumLogFloat64` and `matMsgMergeLogLike`. Build Miking from the branch that
adds them, on top of the latest upstream `develop`:

```bash
git clone -b smc-externals https://github.com/gizemcaylak/miking.git
cd miking && make install prefix=$HOME/.local/miking-smc ocamllibdir=$HOME/.local/miking-smc/ocamllib
cat > $HOME/.local/miking-smc/env.sh <<'ENV'
export PATH=$HOME/.local/miking-smc/bin:$PATH
export OCAMLPATH=$HOME/.local/miking-smc/ocamllib${OCAMLPATH:+:$OCAMLPATH}
export MCORE_LIBS=stdlib=$HOME/.local/miking-smc/lib/mcore/stdlib
ENV
source $HOME/.local/miking-smc/env.sh
cd ../miking-dppl && make install BIN_PATH=$HOME/.local/miking-smc/bin \
    SRC_PATH=$HOME/.local/miking-smc/lib/mcore/coreppl
```

The private prefix keeps this toolchain apart from any other Miking install;
`source ~/.local/miking-smc/env.sh` before running anything below. A stock Miking
fails with `No implementation for external externalExtArrSumLogFloat64`.
`run_grid.py` hashes the repository sources but not the toolchain, so pass
`--force-compile` after rebuilding `mi` or `cppl`. Python tools need `numpy` and `pyyaml`.
The MrBayes reference needs `mb` on the path.

Files that use CorePPL syntax (`assume`, `weight`, ...) are `.dppl`; plain MExpr
helpers and data stay `.mc`. Includes are not transitive, so each file includes
what it uses.

## Models

| model | what it does |
|---|---|
| `coalescent-original` | plain SMC: uniform merge pair, `Exponential 10` waiting times |
| `coalescent-original-dist` | distance-guided pair proposal and Gamma age proposal, importance-corrected |
| `coalescent-original-lookahead` | lookahead resampling (`lookN`, `m`, `beta`); also `cache`, `tail`, `ages`, `moves` (node-slider rejuvenation) and `topo` (NNI/SPR moves) |
| `coalescent-original-lookahead-distpair` | lookahead with the distance pair proposal |

The likelihood helpers shared by all four are in
`coreppl/models/tree-inference/helper/` (`buildTree.mc`, `pairdist.dppl`, `postProcess.dppl`).

## Manifests

| file | what it holds |
|---|---|
| `experiments/datasets.yaml` | the primates dataset: paths, `ntax`/`nchar`, the MrBayes `treeagepr` |
| `experiments/models.yaml` | the four models above, their templates and stdin protocol |
| `experiments/references.yaml` | MrBayes stepping-stone log Z and the MCMC run used for topologies |

## Tools

```
tools/gen_benchmarks.py    manifests + templates -> smc/benchmarks/<model>-primates.dppl
tools/run_grid.py          compile + run a (model x particles x seed) grid, resumable
tools/collect.py           per-run meta.json -> runs.csv / summary.csv
tools/lookahead_grid.py    lookahead (lookN, m) grid with log Z and topology summaries
tools/lookahead_table.py   tables for one lookahead grid
tools/method_comparison.py one page comparing every method run so far (log Z gap,
                           MrBayes clades, topology distance, time)
tools/mrbayes_clades.py    MrBayes clade and topology frequencies from the MCMC .t files
tools/runtime_tables.py    wall-time and memory tables
tools/run_mrbayes.py       MrBayes SS (log Z) and MCMC (samples) references
tools/verify_lookahead.sh  byte-identity check for changes to the lookahead model
tools/cmp_steps.py         numeric compare of two steps.txt traces (used by the above)
```

## Running

```bash
python3 tools/gen_benchmarks.py --check      # drivers reproduce from the manifests

python3 tools/run_grid.py --experiment grid --datasets primates \
    --models coalescent-original coalescent-original-dist \
             coalescent-original-lookahead coalescent-original-lookahead-distpair \
    --particles 1000 10000 --repeats 10

python3 tools/collect.py --experiment grid --summary
python3 tools/method_comparison.py
```

Output goes to `coreppl/models/tree-inference/smc/results/<experiment>/`. A run whose
`meta.json` exists is skipped, so re-running a command resumes it. Pass `--rerun` to
force a run again. Every run sets `PPL_SEED`, so a run is reproducible bit for bit.

Lookahead settings come from the `lookahead:` block of `models.yaml`. Override them per
grid with `tools/lookahead_grid.py`.

## Correctness checks

- `smc/check_toy4.py`: on a 4-taxon toy (`data/toy4.mc`), the plain and lookahead
  arms (N = 1,000, 10 runs each) against the MrBayes stepping-stone log Z (−79.31,
  from `smc/mrbayes/toy4_ss.nex`). It uses the hand-written driver
  `smc/benchmarks/coalescent-original-lookahead-dist-toy4.dppl`. About a minute.
- `tools/verify_lookahead.sh <dir>` to capture output, then `tools/verify_lookahead.sh <dir> --check` after
  a change: `tl.txt`/`sp.txt` must be byte-identical at a fixed seed.

## MrBayes reference

`smc/mrbayes/primates_mcmc.nex` is the MCMC input, and its `.run{1,2}.t/.p` outputs are
what the topology and clade comparisons read. `primates_ss.nex` is the stepping-stone
input. The log Z used for comparison (−6485.51) is the coupled stepping-stone value in
`references.yaml`.
