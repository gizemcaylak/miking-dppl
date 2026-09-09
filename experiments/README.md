# Tree-inference experiments

Adding a dataset or a model is a manifest edit, not a directory of copy-pasted
files. Everything below hangs off two manifests and five scripts in `tools/`.

## Manifests

| file | what it holds |
|---|---|
| `experiments/datasets.yaml` | one entry per dataset: paths, `ntax`/`nchar`, the MrBayes `treeagepr`, calibration `tier`, and which models it participates in |
| `experiments/models.yaml` | one entry per templatable driver: template name, whether it needs a distance matrix, and its scope |
| `experiments/references.yaml` | MrBayes ground truth, written by `run_mrbayes.py` |

`references.yaml` replaces the constants that used to be hardcoded in the
runners (`MRBAYES_LOGZ = -6485.51`, `NAIVE_LOGZ`, `MRBAYES_CHERRY_PP`, ...).

## Tools

```
tools/nexus2mc.py         NEXUS  -> data/lakner/*.mc, distance_*.mc, mrbayes/*.nex
tools/gen_benchmarks.py   manifests + templates -> smc/benchmarks/<model>-<dataset>.mc
tools/run_grid.py         compile + run a (dataset x model x particles x seed) grid
tools/run_mrbayes.py      MrBayes SS (logZ) and MCMC (samples) references
tools/collect.py          per-run meta.json -> runs.csv / summary.csv
tools/verify_datasets.py  round-trip every converted dataset against its NEXUS
tools/verify_lookahead.sh output byte-identity for changes to the lookahead model
tools/cmp_steps.py        numeric compare of two steps.txt traces (used by the above)
```

## Adding a dataset

```bash
python3 tools/nexus2mc.py path/to/new.nex     # writes .mc + _pat.mc + distance + .nex
$EDITOR experiments/datasets.yaml             # add the entry (and its _pat entry)
python3 tools/verify_datasets.py              # gate 4: both round-trip
python3 tools/gen_benchmarks.py --check       # existing drivers still reproduce
python3 tools/gen_benchmarks.py               # write the new drivers
```

## Running

```bash
# calibrate first: one cheap run per dataset, records wall time and peak RSS
python3 tools/run_grid.py --experiment calib --models coalescent-original \
    --particles 1000 --repeats 1 --workers 1

# then the grid, memory-aware and resumable
python3 tools/run_grid.py --experiment grid \
    --models coalescent-original coalescent-original-dist coalescent-original-lookahead \
    --particles 1000 10000 --repeats 10 --rss-estimate-mb 400

python3 tools/collect.py --experiment grid --summary
```

Runs are resumable: a run whose `meta.json` exists is skipped, and nothing ever
deletes the output tree. Re-running the same command after an interruption
picks up where it stopped. Pass `--rerun` to force.

## Conventions worth knowing

**Encoding.** `A=0 C=1 G=2 T=3 U=3`, everything else `4`. `helper/buildTree.mc`
maps state 4 to the flat `(1,1,1,1)` leaf message and *errors* on anything
outside `0..4`. The converter refuses partial IUPAC codes (`R Y S W K M B D H
V`) rather than folding them into 4, which would discard information MrBayes
keeps — four of the twelve Lakner files are excluded on exactly this ground.

**Distance matrices** are raw Hamming *counts* as floats, counting gap-vs-base
as a difference, strictly lower triangular with `n-1` rows. The models consume
the entry as a count (`x = (4/3)*(c/seqLen)`), not a proportion. Note this
deliberately differs from `initWeight` and the lookahead model's internal
`pdist`, which both skip state 4 — a pre-existing inconsistency, left alone.

**Site-pattern compression.** `nexus2mc.py` also emits `<name>_pat.mc`: the
distinct alignment columns only, with `siteCounts` giving how many real columns
each stands for. A dataset entry with `compressed: true` points at that file,
and `gen_benchmarks.py` then leaves `siteCounts` to come from the data file
instead of defining the all-ones vector. Every per-site quantity in the driver
— `initWeight`, the leaf totals, the merge kernel's log-likelihood, the
`pdist` Hamming proportions — is weighted by it, so the two forms are the same
model: on `data27_1949` and `data50_378` at a fixed seed the compressed run
returns byte-identical `tl`/`sp` output (same topologies, same branch lengths,
same weights, same logZ), with per-step traces agreeing to ~1e-12. Only the
lookahead model reads `siteCounts` today, so only it is generated for `_pat`
datasets. 35–68% of columns are duplicates, which is a 1.0–1.5x saving on the
O(L) part of the cost and nothing on the O(n^3) rollout part — so it helps most
on the small-n, long-alignment sets and least at n=50+.

**MrBayes priors are n-dependent:** `treeagepr=gamma((n-1)/10, sqrt(n-1)/10)`,
so that the tree-age prior matches the `Exponential 10.` branch increments in
the CorePPL models. `nexus2mc.py` recomputes it per dataset.

**SS vs MCMC.** Stepping-stone gives the marginal likelihood; its posterior
sample is not usable. Tree samples and clade support come from the MCMC run.

**logZ** is the first line of the `tl` file, written by `postProcessTree`. It is
never on stdout.

**Seeds.** Every run sets `PPL_SEED`, so runs are reproducible and the
byte-identity checks below are possible.

## Verification gates

| gate | command | what it proves |
|---|---|---|
| 1 | `tools/nexus2mc.py --verify` | the converter reproduces `M336_pruned.mc` and `distance_M336.mc` byte-for-byte, and the `treeagepr` formula matches all three hand-written blocks |
| 2 | `tools/gen_benchmarks.py --check` | every generated driver reproduces byte-for-byte from the templates (this covered the 27 pre-existing hand-written ones before they were adopted) |
| 3 | `tools/verify_lookahead.sh <dir> --check` | a change to `smc/models/coalescent-original-lookahead.mc` is inert, by output identity under a fixed seed. Gate 2 cannot see such a change: the drivers only `include` the library. `tl`/`sp` must be byte-identical; `steps.txt` is a float trace and is compared to a relative tolerance (`STEPS_TOL`, default 1e-9) so that a pure reassociation does not read as a failure |
| 4 | `tools/verify_datasets.py` | every converted `.mc` round-trips against its NEXUS, and the pattern sidecar reproduces the column multiset |
| 6 | run `M336` and `data27_1949` at the same seed | the converted file feeds the pipeline exactly as the hand-made one does — same matrix, different path, byte-identical output |

Gate 5 is the smoke run and gate 7 the calibration sweep; both are just
`run_grid.py` invocations.

## What the generator does not own

The one-off experiment drivers — `-compare*`, `-top3`, `-forests`,
`-wrongorder`, `-scoretree`, `-ess*`, `-distpair-ess`, `-lookahead-check`,
`-lookahead-dist` — inline experiment-specific logic and hardcoded taxon-id
merge orders. They stay hand-written. So does
`coalescent-original-lookahead-toy4.mc`, which predates the `sel=1`
distance-guided path and is a genuinely different model.
