include "../../data/lakner/data27_1949.mc"
include "../../data/lakner/distance_data27_1949.mc"
include "../models/coalescent-original-lookahead-distpair.mc"
include "../../helper/buildTree.mc"
include "../../helper/postProcess.mc"

-- stdin format:  K:lookN:beta:sel:m:kShape:eps:rjTopo:steps:tl:sp
--   rjTopo = narrow-exchange topology moves per resample (0 = off)
--   eps = defensive-mixture weight on the pair proposal (0 = off, 0.1 recommended)
--   kShape <= 0 draws the age from the Exponential 10. prior (the distpair
--   ablation); kShape > 0 proposes it from Gamma(kShape, theta) with theta set
--   from the pair's Hamming count, corrected back to the prior.
mexpr

let q = [negf 1., divf 1. 3., divf 1. 3., divf 1. 3.,
 divf 1. 3., negf 1., divf 1. 3., divf 1. 3.,
 divf 1. 3., divf 1. 3., negf 1., divf 1. 3.,
 divf 1. 3., divf 1. 3., divf 1. 3., negf 1.] in
let q:Mat Float = matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64 q) in
let trees:[Tree] = buildForest data [] 0 (length data) seqLength in

-- How many real alignment columns each column of `data` stands for: all ones
-- for an uncompressed alignment, the pattern multiplicities for a site-
-- compressed one. Every per-site quantity below (initWeight, the leaf totals,
-- the merge kernel's log-likelihood, the Hamming distances) is weighted by it,
-- which is exactly what makes the compressed and uncompressed forms of a
-- dataset describe the same alignment. 1.0 *. x is exact in IEEE, so on
-- uncompressed data carrying the weights changes no bit of the result.
let siteCounts : [Int] = create seqLength (lam. 1) in
let siteWeightsF : [Float] = map int2float siteCounts in
let siteWeights : ExtArr Float = extArrOfSeq extArrKindFloat64 siteWeightsF in

let initWeight =
  foldl (lam acc. lam l.
    foldli (lam acc. lam j. lam s.
      if eqi s 4 then acc
      else addf acc (mulf (get siteWeightsF j) (log 0.25))) acc l)
    0. data in
-- Leaf total_loglikes, indexed by Leaf.id. Constant for the whole program (leaf
-- messages are built once by buildForest and shared by every particle), so this
-- is computed here, outside `infer`, and read back by nodeTotal.
let leafTotals : [Float] = map (lam t. total_loglikes_w (getMsg t) siteWeightsF) trees in

-- Leaf Hamming (proportion-differing) matrix, flattened nl x nl; used only
-- by the distance-guided predictor (sel = 1).
let nl = length data in
let siteIdx = create seqLength (lam i. i) in
-- Weighted by siteCounts so a compressed alignment gives the same proportion.
let pdist = lam s1. lam s2.
  match foldl
    (lam acc. lam i.
      let x = get s1 i in
      let y = get s2 i in
      let c = get siteCounts i in
      if or (eqi x 4) (eqi y 4) then acc
      else (addi acc.0 (if eqi x y then 0 else c), addi acc.1 c))
    (0, 0) siteIdx
  with (nDiff, nTot) in
  divf (int2float nDiff) (int2float (maxi nTot 1)) in
let dm = join (create nl (lam i. create nl (lam j. pdist (get data i) (get data j)))) in

match fileReadLine fileStdin with Some info in
match strSplit ":" info with [p, lookNs, betas, sels, ms, kShapes, epss, rjTopos, filenameSteps, filenameTl, filenameSp] in
let lookN = floorfi (string2float lookNs) in
let beta = string2float betas in
let sel = floorfi (string2float sels) in
let m = floorfi (string2float ms) in
let kShape = string2float kShapes in
let eps = string2float epss in
let rjTopo = floorfi (string2float rjTopos) in

-- The distance-informed pair proposal works on partitions of leaf ids plus the
-- flattened symmetric Hamming-count matrix, both updated at every merge. This
-- is the same setup the coalescent-original-dist drivers use.
let partitions:[Partition] = create (length trees) (lam i:Int. partSingleton i) in
match triToFlatSymArr distanceMatrix with dFlat in

match fileWriteOpen filenameSteps with Some wc in
let model = (lam. modelLookaheadDistPair trees seqLength q dm nl lookN beta sel m kShape eps rjTopo wc initWeight leafTotals siteWeights partitions dFlat) in
let dist = infer (BPF {particles = floorfi (string2float p), cps="partial"}) model in
fileWriteFlush wc;
fileWriteClose wc;

postProcessTree dist filenameTl filenameSp true
