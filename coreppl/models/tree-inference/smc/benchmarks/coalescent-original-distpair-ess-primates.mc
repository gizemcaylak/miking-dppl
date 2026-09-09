-- Distance-informed PAIR proposal on primates, instrumented for per-step ESS.
--
-- ABLATION that isolates the pair-selection effect: identical to the uniform arm
-- (coalescent-original-compare-free-primates.mc) in EVERY respect -- same Exp(10) age
-- prior drawn straight from the prior, same likelihood weighting -- EXCEPT the merge
-- pair is drawn from the distance-informed proposal instead of uniformly. So the ESS
-- difference vs the uniform arm is attributable to pair selection alone, and the arm is
-- directly comparable to the uniform and MAP-oracle arms (which share the Exp age prior).
--
-- The full distance method also replaces the age proposal (Gamma); that is deliberately
-- NOT done here, to keep this figure about pair selection. Per-step incr is therefore
--    incr = (logU - log p[idx])            -- pair-proposal importance weight
--         + (lw_node - lw_left - lw_right)  -- tree likelihood
-- (no age importance weight, because the age is drawn from the prior with no correction).
--
-- stdin format (matches run_model in run_myopic_primates.py):  K:steps:ignored:tl:sp

include "../../data/primates_pruned.mc"
include "../../data/distance_primates.mc"
include "../models/coalescent-original-dist.mc"   -- cluster helpers, propose, dist-ext
include "../../helper/buildTree.mc"
include "../../helper/postProcess.mc"

-- Instrumented copy of `propose` (see coalescent-original-dist-ess-primates.mc): same
-- effects, plus it returns logIW = logU - log p[idx], the net proposal importance weight.
let proposeTraced = lam d. lam partitions. lam f. lam n.
  match pairCalcP partitions n d f with (idxPairs, pairSets, p) in
  let pairU = assume (TreeInferenceCategorical p pairSets) in
  cancel (observe pairU (TreeInferenceCategorical p pairSets));
  let logU = log (divf 1. (int2float (length p))) in
  weight logU;
  let idx = indexOfUnion pairSets pairU in
  let logIW = subf logU (log (get p idx)) in
  let idxPair = get idxPairs idx in
  let i = idxPair.0 in
  let j = idxPair.1 in
  let min = mini i j in
  let max = maxi i j in
  let pi = get partitions i in
  let pj = get partitions j in
  let mergedSet = partUnion pi pj in
  let partitionsNew =
    join ([ slice partitions 0 min,
            slice partitions (addi min 1) max,
            slice partitions (addi max 1) n,
            [mergedSet] ]) in
  let dNew = newDistanceMatrix n d idxPair in
  (idxPair, partitionsNew, dNew, logIW)

-- Distance pair proposal + Exp(10) age prior (as in clusterFree) + per-step traces.
recursive
let clusterTraced =
  lam q. lam trees. lam partitions. lam maxAge. lam seqLen. lam n. lam d. lam n_0.
  lam wc:WriteChannel.
  if eqi n 1 then trees else
  let seqLenF = int2float seqLen in
  let k = 4.0 in
  let dVals = flattenSymmetricFlatArr n d (lam x. x) in
  let dMean = divf (foldl (lam a. lam v. addf a v.1) 0.0 dVals) (int2float (length dVals)) in
  let dVar = divf (foldl (lam a. lam v. addf a (mulf (subf v.1 dMean) (subf v.1 dMean))) 0.0 dVals) (int2float (length dVals)) in
  let beta = if gtf dVar 1e-10 then divf 1.0 (sqrt dVar) else divf k seqLenF in
  let logf2 = logProposeFun beta seqLenF in
  match proposeTraced d partitions logf2 n with (idxPair, newPartitions, dNew, logIWprop) in
  let leftChild = get trees idxPair.0 in
  let rightChild = get trees idxPair.1 in
  let children = [leftChild, rightChild] in
  -- Age drawn straight from the prior, exactly as the uniform arm does (no correction).
  let t = assume (Exponential 10.) in
  let age = addf t maxAge in
  let ps = map (lam c. matTranspose (matExpExn (matScale (subf age (getAge c)) q))) children in
  let leftPost = applyPRows (get ps 0) (getMsg leftChild) in
  let rightPost = applyPRows (get ps 1) (getMsg rightChild) in
  let node_msg = matElemMulExn leftPost rightPost in
  let lw_left = total_loglikes (getMsg leftChild) in
  let lw_right = total_loglikes (getMsg rightChild) in
  let lw_node = total_loglikes node_msg in
  let incrW = subf lw_node (addf lw_left lw_right) in
  let totalIncr = addf logIWprop incrW in
  fileWriteString wc (join ["[STEP] n=", int2string n, " incr=", float2string totalIncr, "\n"]);
  -- Build the new forest BEFORE the resample checkpoint. Under `cps=partial`
  -- the continuation captures only what is still free after `resample`, so
  -- doing this first lets `trees` and both children die here instead of
  -- surviving the checkpoint. `stripMsg` drops each child's partial-likelihood
  -- matrix as it leaves the forest -- only forest roots are ever read again.
  let parent = Node {age=age, msg=node_msg, left=stripMsg leftChild, right=stripMsg rightChild, lastWeight=0.} in
  let min = mini idxPair.0 idxPair.1 in
  let max = maxi idxPair.0 idxPair.1 in
  let new_trees = join ([slice trees 0 min, slice trees (addi min 1) max, slice trees (addi max 1) n, [parent]]) in
  weight (negf lw_left);
  weight (negf lw_right);
  weight lw_node;
  resample;
  fileWriteString wc (join ["[POST] n=", int2string n, " incr=", float2string totalIncr, "\n"]);
  clusterTraced q new_trees newPartitions age seqLen (subi n 1) dNew n_0 wc
end

let modelDistTraced =
  lam trees. lam seqLength. lam q. lam partitions. lam distanceMatrix. lam initWeight.
  lam wc:WriteChannel.
  weight initWeight;
  clusterTraced q trees partitions 0.0 seqLength (length trees) distanceMatrix (length trees) wc

mexpr

let q = [negf 1., divf 1. 3., divf 1. 3., divf 1. 3.,
 divf 1. 3., negf 1., divf 1. 3., divf 1. 3.,
 divf 1. 3., divf 1. 3., negf 1., divf 1. 3.,
 divf 1. 3., divf 1. 3., divf 1. 3., negf 1.] in
let q:Mat Float = matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64 q) in
let trees:[Tree] = buildForest data [] 0 (length data) seqLength in
let partitions:[Partition] = create (length trees) (lam i:Int. partSingleton i) in
match triToFlatSymArr distanceMatrix with dFlat in
let initWeight = foldl (lam acc. lam l. foldl (lam acc. lam s. if eqi s 4 then acc else addf acc (log 0.25)) acc l) 0. data in

match fileReadLine fileStdin with Some info in
match strSplit ":" info with [p, filenameSteps, _ignored, filenameTl, filenameSp] in

match fileWriteOpen filenameSteps with Some wc in
let modelI = (lam. modelDistTraced trees seqLength q partitions dFlat initWeight wc) in
let dist = infer (BPF {particles = floorfi (string2float p), cps="partial"}) modelI in
fileWriteFlush wc;
fileWriteClose wc;

postProcessTree dist filenameTl filenameSp true
