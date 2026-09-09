# smc/ cleanup — 2026-09-08

Removed as redundant. None of this was tracked in git, so it is listed here
for the record. Everything below is reproducible by re-running the tool named.

## MrBayes stepping-stone sample files (~2.0 GB)

SS posterior samples are unusable in this project — the marginal likelihood
comes from SS, but trees and clade support always come from the MCMC runs.
The logZ these runs produced survives in the `.ss` files and the `*_run.log`
files, both kept. Regenerate with `tools/run_mrbayes.py --kind ss`.

- `mrbayes/myopic_toy_ss.nex.run1.p` (57 MB)
- `mrbayes/myopic_toy_ss.nex.run1.t` (171 MB)
- `mrbayes/myopic_toy_ss.nex.run2.p` (57 MB)
- `mrbayes/myopic_toy_ss.nex.run2.t` (171 MB)
- `mrbayes/primates_ss.nex.p` (58 MB)
- `mrbayes/primates_ss.nex.t` (345 MB)
- `mrbayes/primates_ss_mc.nex.run1.p` (58 MB)
- `mrbayes/primates_ss_mc.nex.run1.t` (345 MB)
- `mrbayes/primates_ss_mc.nex.run2.p` (58 MB)
- `mrbayes/primates_ss_mc.nex.run2.t` (345 MB)
- `mrbayes/toy_ss.nex.p` (58 MB)
- `mrbayes/toy_ss.nex.t` (113 MB)
- `mrbayes/toy_ss_user.nex.p` (58 MB)
- `mrbayes/toy_ss_user.nex.t` (113 MB)

## Superseded MrBayes run archives (~412 MB)

- `mrbayes/_oldrun_ss/` (403 MB)
- `mrbayes/_oldrun_mcmc/` (8.7 MB)

## Raw SMC scratch (~189 MB)

Per-run `tl_*.txt` / `sp_*.txt` from earlier sweeps. Regenerate with the
relevant `run_*.py`, or `tools/run_grid.py` for new work.

- `primates_results/tmp/`, `primates_results/tmp_rerun/` (60 MB each)
- `toy_results/tmp/` (21 MB), `logz_results/tmp/` (48 MB)
- `primates_results/_oldcache/` (8 KB)

## Regenerable caches

- `smc/__pycache__/`, `mrbayes/*.ckp~` (264 KB)
