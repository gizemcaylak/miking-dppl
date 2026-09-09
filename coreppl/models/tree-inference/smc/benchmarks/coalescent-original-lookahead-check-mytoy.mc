-- Telescoping / no-bias check for lookahead SMC on the myopic toy.
--
-- Removes every degree of freedom except the rollout's own randomness: the
-- merge order is FORCED to the true ranked order and the node ages are FIXED
-- to the true ages, N = 1 particle. Under these conditions the telescoping
-- identity sum(applied) = sum(incrW) predicts that
--     naive (mode 0), full-sweep lookahead (mode 1, m=0),
--     and random-rollout lookahead (mode 1, m>=1, any beta)
-- all report the IDENTICAL logZ on every run, even though the random rollout
-- changes the per-step applied weights from run to run. Any bias in the
-- weighting scheme would show up as scatter across repeated m>=1 runs.
--
-- Two regimes via sampleAges:
--   sampleAges = 0: ages FIXED to the truth, N = 1 -- the bit-identity check
--     (all modes must report the identical logZ on every run).
--   sampleAges = 1: ages SAMPLED (Exp(10) increments, as in the real model),
--     K particles -- the pinned-target unbiasedness check: resampling now acts
--     on the (possibly rollout-corrupted) weights, and every mode targets the
--     same forced-order constant Z_forced, so the replicate means must agree.
--
-- stdin format:  mode:beta:m:sampleAges:K:steps:tl:sp   (mode 0 = naive, 1 = lookahead)

include "../../data/myopic_toy.mc"
include "../models/coalescent-original-forced.mc"
include "../../helper/buildTree.mc"
include "../../helper/postProcess.mc"

-- Incremental log-likelihood (and node message) of merging roots a,b at age.
let mergeEval = lam q. lam a. lam b. lam age.
  let pa = matTranspose (matExpExn (matScale (subf age (getAge a)) q)) in
  let pb = matTranspose (matExpExn (matScale (subf age (getAge b)) q)) in
  let msg = matElemMulExn (applyPRows pa (getMsg a)) (applyPRows pb (getMsg b)) in
  let s = subf (total_loglikes msg)
               (addf (total_loglikes (getMsg a)) (total_loglikes (getMsg b))) in
  (msg, s)

let lookDeltas = [0.01, 0.03, 0.1, 0.3]

let pairIdxs = lam k.
  filter (lam p. lti p.0 p.1)
    (join (create k (lam i. create k (lam j. (i, j)))))

let evalPairBest = lam q. lam trees. lam maxAge. lam p.
  match p with (i, j) in
  let a = get trees i in
  let b = get trees j in
  let age0 = addf maxAge (head lookDeltas) in
  match mergeEval q a b age0 with (m0, s0) in
  foldl
    (lam acc. lam d.
      let age = addf maxAge d in
      match mergeEval q a b age with (m, s) in
      if gtf s acc.0 then (s, i, j, age, m) else acc)
    (s0, i, j, age0, m0)
    (tail lookDeltas)

recursive let predictW = lam q. lam trees. lam maxAge. lam depth. lam m. lam acc.
  if eqi depth 0 then acc else
  let k = length trees in
  if lti k 2 then acc else
  let numPairs = divi (muli k (subi k 1)) 2 in
  let ps =
    if leqi m 0 then pairIdxs k else
    if geqi m numPairs then pairIdxs k else
    create m (lam. let p = pickpair k in (mini p.0 p.1, maxi p.0 p.1)) in
  let first = evalPairBest q trees maxAge (head ps) in
  let best = foldl
    (lam bacc. lam p.
      let cand = evalPairBest q trees maxAge p in
      if gtf cand.0 bacc.0 then cand else bacc)
    first (tail ps) in
  match best with (s, i, j, age, msg) in
  let parent = Node {age=age, msg=msg, left=get trees i, right=get trees j,
                     lastWeight=0.0} in
  let nt = join [slice trees 0 i, slice trees (addi i 1) j,
                 slice trees (addi j 1) k, [parent]] in
  predictW q nt age (subi depth 1) m (addf acc s)
end

recursive
let clusterCheck =
  lam q. lam trees. lam n. lam mode. lam beta. lam m. lam sampleAges.
  lam maxAge. lam mergeOrder. lam ages. lam wc:WriteChannel. lam prevPsi.
  if eqi n 1 then trees else
  match mergeOrder with [(leftIds, rightIds)] ++ restOrder in
  match ages with [fixedAge] ++ restAges in
  let age = if eqi sampleAges 0 then fixedAge
            else addf maxAge (assume (Exponential 10.)) in
  let ia = findTreeByLeafIds trees leftIds in
  let ib = findTreeByLeafIds trees rightIds in
  let pairs = if lti ia ib then (ia, ib) else (ib, ia) in
  let leftChild  = get trees pairs.0 in
  let rightChild = get trees pairs.1 in
  match mergeEval q leftChild rightChild age with (node_msg, incrW) in
  -- The children leave the forest here for good; `stripMsg` drops their
  -- partial-likelihood matrices. NOTE: the rollout parent inside predictW is
  -- deliberately NOT stripped -- its children are live forest roots that stay
  -- reachable through `trees` regardless, so stripping there would allocate a
  -- node per candidate and save nothing.
  let parent = Node {age=age, msg=node_msg, left=stripMsg leftChild, right=stripMsg rightChild,
                     lastWeight=0.0} in
  let lo = mini pairs.0 pairs.1 in
  let hi = maxi pairs.0 pairs.1 in
  let new_trees = join ([slice trees 0 lo, slice trees (addi lo 1) hi,
                         slice trees (addi hi 1) n, [parent]]) in
  let nEff = mini 3 (subi n 2) in
  let psi = if eqi mode 0 then 0. else
            if lti nEff 1 then 0. else
            predictW q new_trees age nEff m 0. in
  let applied = addf incrW (mulf beta (subf psi prevPsi)) in
  fileWriteString wc (join ["[STEP] n=", int2string n,
               " raw=", float2string incrW,
               " applied=", float2string applied, "\n"]);
  weight applied;
  resample;
  clusterCheck q new_trees (subi n 1) mode beta m sampleAges age
               restOrder restAges wc psi
end

let modelCheck =
  lam trees. lam q. lam mode. lam beta. lam m. lam sampleAges.
  lam mergeOrder. lam ages. lam wc:WriteChannel. lam initWeight.
  weight initWeight;
  clusterCheck q trees (length trees) mode beta m sampleAges 0.
               mergeOrder ages wc 0.

mexpr

let q = [negf 1., divf 1. 3., divf 1. 3., divf 1. 3.,
 divf 1. 3., negf 1., divf 1. 3., divf 1. 3.,
 divf 1. 3., divf 1. 3., negf 1., divf 1. 3.,
 divf 1. 3., divf 1. 3., divf 1. 3., negf 1.] in
let q:Mat Float = matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64 q) in
let trees:[Tree] = buildForest data [] 0 (length data) seqLength in
let initWeight = foldl (lam acc. lam l. foldl (lam acc. lam s. if eqi s 4 then acc else addf acc (log 0.25)) acc l) 0. data in

-- True ranked merge order with the TRUE (fixed) node ages: all sampling
-- removed from the main path; only the rollout (m >= 1) draws randomness.
let mapOrder:[([Int],[Int])] = [
  ([2], [3]),
  ([4], [5]),
  ([0], [1]),
  ([2,3], [4,5]),
  ([0,1], [2,3,4,5])
] in
let trueAges = [0.03, 0.05, 0.14, 0.15, 0.18] in

match fileReadLine fileStdin with Some info in
match strSplit ":" info with [modes, betas, ms, sampleAgess, ks, filenameSteps, filenameTl, filenameSp] in
let mode = floorfi (string2float modes) in
let beta = string2float betas in
let m = floorfi (string2float ms) in
let sampleAges = floorfi (string2float sampleAgess) in
let k = floorfi (string2float ks) in

match fileWriteOpen filenameSteps with Some wc in
let model = (lam. modelCheck trees q mode beta m sampleAges mapOrder trueAges wc initWeight) in
let dist = infer (BPF {particles = k, cps="partial"}) model in
fileWriteFlush wc;
fileWriteClose wc;

postProcessTree dist filenameTl filenameSp true
