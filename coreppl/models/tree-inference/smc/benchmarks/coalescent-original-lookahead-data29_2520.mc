include "../../data/lakner/data29_2520.mc"
include "../models/coalescent-original-lookahead.mc"
include "../../helper/buildTree.mc"
include "../../helper/postProcess.mc"

-- stdin format:  K:lookN:beta:sel:m:steps:tl:sp
mexpr

let q = [negf 1., divf 1. 3., divf 1. 3., divf 1. 3.,
 divf 1. 3., negf 1., divf 1. 3., divf 1. 3.,
 divf 1. 3., divf 1. 3., negf 1., divf 1. 3.,
 divf 1. 3., divf 1. 3., divf 1. 3., negf 1.] in
let q:Mat Float = matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64 q) in
let trees:[Tree] = buildForest data [] 0 (length data) seqLength in
let initWeight = foldl (lam acc. lam l. foldl (lam acc. lam s. if eqi s 4 then acc else addf acc (log 0.25)) acc l) 0. data in
-- Leaf total_loglikes, indexed by Leaf.id. Constant for the whole program (leaf
-- messages are built once by buildForest and shared by every particle), so this
-- is computed here, outside `infer`, and read back by nodeTotal.
let leafTotals : [Float] = map (lam t. total_loglikes (getMsg t)) trees in
-- Per-site weights for the fused merge kernel: one per alignment column. All
-- ones for an uncompressed alignment (1.0 *. x is exact, so this costs nothing
-- numerically); pattern counts go here if site compression is enabled.
let siteWeights : ExtArr Float =
  extArrOfSeq extArrKindFloat64 (create seqLength (lam. 1.0)) in

-- Leaf Hamming (proportion-differing) matrix, flattened nl x nl; used only
-- by the distance-guided predictor (sel = 1).
let nl = length data in
let siteIdx = create seqLength (lam i. i) in
let pdist = lam s1. lam s2.
  match foldl
    (lam acc. lam i.
      let x = get s1 i in
      let y = get s2 i in
      if or (eqi x 4) (eqi y 4) then acc
      else (addi acc.0 (if eqi x y then 0 else 1), addi acc.1 1))
    (0, 0) siteIdx
  with (nDiff, nTot) in
  divf (int2float nDiff) (int2float (maxi nTot 1)) in
let dm = join (create nl (lam i. create nl (lam j. pdist (get data i) (get data j)))) in

match fileReadLine fileStdin with Some info in
match strSplit ":" info with [p, lookNs, betas, sels, ms, filenameSteps, filenameTl, filenameSp] in
let lookN = floorfi (string2float lookNs) in
let beta = string2float betas in
let sel = floorfi (string2float sels) in
let m = floorfi (string2float ms) in

match fileWriteOpen filenameSteps with Some wc in
let model = (lam. modelLookahead trees seqLength q dm nl lookN beta sel m wc initWeight leafTotals siteWeights) in
let dist = infer (BPF {particles = floorfi (string2float p), cps="partial"}) model in
fileWriteFlush wc;
fileWriteClose wc;

postProcessTree dist filenameTl filenameSp true
