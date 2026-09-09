-- Distance-informed proposal on primates, instrumented for per-step ESS.
--
-- This is a TRACED copy of coalescent-original-dist-primates.mc. It emits the same
-- [STEP]/[POST] per-particle lines as coalescent-original-compare-free-primates.mc so
-- run_myopic_primates.py can compute an apples-to-apples effective sample size for the
-- data-informed proposal, alongside the uniform and MAP-oracle arms.
--
-- KEY POINT: unlike the uniform arm, the distance arm's per-step weight is NOT just the
-- tree-likelihood increment. It also carries two importance-weight corrections that the
-- resampler sees, so the logged incr must be their SUM:
--    incr = (logU - log p[idx])                         -- pair-proposal IW
--         + (exponentialLogPdf 10 t - gammaLogPdf k th t) -- age-proposal IW
--         + (lw_node - lw_left - lw_right)               -- tree likelihood
-- Logging only the likelihood part would report the wrong ESS (a different quantity than
-- the one the resampler acts on) and would not be comparable to the uniform arm.
--
-- stdin format (matches run_model in run_myopic_primates.py):  K:steps:ignored:tl:sp
-- Species IDs: 0=Tarsius 1=Lemur 2=Homo 3=Pan 4=Gorilla 5=Pongo
--              6=Hylobates 7=M.fus 8=M.mul 9=M.fas 10=M.syl 11=Saimiri

include "../../data/primates_pruned.mc"
include "../../data/distance_primates.mc"
include "../models/coalescent-original-dist.mc"   -- cluster helpers, propose, dist-ext
include "../../helper/buildTree.mc"
include "../../helper/postProcess.mc"

-- Instrumented copy of `propose` (helper/pairdist.mc): identical effects (assume, the
-- proposal-density cancel, and the uniform-prior weight) so inference is unchanged, but
-- it ALSO returns the net proposal importance weight logIW = logU - log p[idx]. That
-- equals exactly what `cancel (observe ... TreeInferenceCategorical) ; weight logU`
-- contribute to the particle, since treeInferenceCategoricalLogPmf p pairSets x reduces
-- to log (get p (indexOfUnion pairSets x)).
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

-- Traced copy of `cluster` (models/coalescent-original-dist.mc): identical model, plus
-- per-step [STEP]/[POST] trace lines carrying the FULL incremental log-weight.
recursive
let clusterTraced =
  lam kShape. lam q. lam trees. lam partitions. lam maxAge. lam seqLen. lam n. lam d. lam n_0.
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
  let aL = getAge leftChild in
  let aR = getAge rightChild in
  let a1 = if gtf aL aR then aL else aR in
  let a2 = if gtf aL aR then aR else aL in
  let c = dGet d n idxPair.0 idxPair.1 in
  let deltaA = subf a1 a2 in
  let rhs = divf (subf (divf c seqLenF) deltaA) 2.0 in
  let thetaClamped = maxf rhs 1e-3 in
  -- mean-preserving scale: mean = kShape*gScale = 0.1*thetaClamped for every kShape,
  -- so sweeping kShape changes only the spikiness (CV = 1/sqrt(kShape)), not the location.
  let gScale = divf (mulf 0.1 thetaClamped) kShape in
  let t = assume (Gamma kShape gScale) in
  (cancel (observe t (Gamma kShape gScale)));
  (observe t (Exponential 10.0));
  let logIWage = subf (exponentialLogPdf 10.0 t) (gammaLogPdf kShape gScale t) in
  let age = addf t maxAge in
  let ps = map (lam c. matTranspose (matExpExn (matScale (subf age (getAge c)) q))) children in
  let leftPost = applyPRows (get ps 0) (getMsg leftChild) in
  let rightPost = applyPRows (get ps 1) (getMsg rightChild) in
  let node_msg = matElemMulExn leftPost rightPost in
  let lw_left = total_loglikes (getMsg leftChild) in
  let lw_right = total_loglikes (getMsg rightChild) in
  let lw_node = total_loglikes node_msg in
  let incrW = subf lw_node (addf lw_left lw_right) in
  let totalIncr = addf (addf logIWprop logIWage) incrW in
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
  clusterTraced kShape q new_trees newPartitions age seqLen (subi n 1) dNew n_0 wc
end

let modelDistTraced =
  lam kShape. lam trees. lam seqLength. lam q. lam partitions. lam distanceMatrix. lam initWeight.
  lam wc:WriteChannel.
  weight initWeight;
  clusterTraced kShape q trees partitions 0.0 seqLength (length trees) distanceMatrix (length trees) wc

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
match strSplit ":" info with [p, filenameSteps, kShapeStr, filenameTl, filenameSp] in
let kShape = string2float kShapeStr in

match fileWriteOpen filenameSteps with Some wc in
let modelI = (lam. modelDistTraced kShape trees seqLength q partitions dFlat initWeight wc) in
let dist = infer (BPF {particles = floorfi (string2float p), cps="partial"}) modelI in
fileWriteFlush wc;
fileWriteClose wc;

postProcessTree dist filenameTl filenameSp true
