-- Lookahead ("prediction") SMC on the n=4 toy dataset, original
-- weighting scheme. Implements the prediction scheme for fixing myopic
-- resampling: at each merge step, run the algorithm forward up to lookN
-- further steps (the PREDICTION, psi) and let it inform the resampling
-- weight before the true likelihoods have arrived.
--
--   applied_k = incrW_k + beta * (psi_k - psi_{k-1})
--
--   psi_k = accumulated prediction weight over the next
--           nEff = min(lookN, steps remaining) merges, from the state AFTER
--           merge k; psi = 0 at the final merge (nothing left to predict),
--           psi_0 = 0 by convention. beta in [0,1] is the trust placed in
--           the prediction: beta = 0 is naive SMC, beta = 1 full lookahead.
--
-- The used-vs-true weight correction is applied INCREMENTALLY: the
-- psi_{k-1} entering step k's weight removes the prediction credited at
-- step k-1 as its predicted merges realize, so per particle-path the psi
-- terms telescope and sum(applied) = sum(incrW) exactly -- the logZ
-- estimator stays consistent (this is the auxiliary-particle-filter form;
-- correcting once at the end instead is equivalent per path but concentrates
-- a huge importance correction in the final step and wrecks the finite-N
-- estimate).
--
-- The prediction itself is a greedy rollout: at each predicted step, choose a
-- candidate set of pairs of current roots, evaluate each at a small grid of
-- age increments (pruning likelihood), and take the best merge. The candidate
-- set is controlled by (sel, m):
--   sel = 0, m = 0     full sweep: every pair (deterministic, O(k^2)/depth)
--   sel = 0, m >= 1    m uniformly random pairs (stochastic, O(m)/depth)
--   sel = 0, m <= -1   |m| STATE-HASH pairs: a deterministic integer hash of
--                      (rollout age, depth, slot) picks the candidates, so
--                      clones always share psi while different particles
--                      still scout different pairs.
--   sel = 1, m >= 1    DISTANCE-GUIDED (Fredrik): the m closest pairs by
--                      average-linkage Hamming distance (leaf matrix computed
--                      once at startup); m = 1 merges the closest pair
--                      outright. Deterministic and accuracy-preserving.
--   In the subsampled sel=0 modes, when |m| >= C(k,2) the full sweep is used,
--   so small late forests -- where the trap lives -- stay exact for free.
-- Any psi stays CORRECT: the realized psi credited at step k is the value
-- debited at step k+1, so the telescoping (and the logZ estimator's
-- unbiasedness) holds for any predictor; (sel, m) trades protection for cost.
--
-- stdin format:  K:lookN:beta:sel:m:steps:tl:sp
-- Taxa ids: 0=a 1=b 2=c 3=d.
--
-- Same code as coalescent-original-lookahead-primates.mc, on toy4. It exists
-- because coalescent-original-lookahead-toy4.mc has no `sel` switch (its stdin
-- is K:lookN:beta:m:...), so the distance-guided predictor could not be
-- demonstrated on 4 leaves at all. Nothing else differs.

include "../../data/toy4.mc"
include "../models/coalescent-original-forced.mc"
include "../../helper/buildTree.mc"
include "../../helper/postProcess.mc"

let fmin = lam a. lam b. if ltf a b then a else b

-- Incremental log-likelihood (and node message) of merging roots a,b at age.
let mergeEval = lam q. lam a. lam b. lam age.
  let pa = matTranspose (matExpExn (matScale (subf age (getAge a)) q)) in
  let pb = matTranspose (matExpExn (matScale (subf age (getAge b)) q)) in
  let msg = matElemMulExn (applyPRows pa (getMsg a)) (applyPRows pb (getMsg b)) in
  let s = subf (total_loglikes msg)
               (addf (total_loglikes (getMsg a)) (total_loglikes (getMsg b))) in
  (msg, s)

-- Age increments tried per candidate merge in the prediction (best is kept).
let lookDeltas = [0.01, 0.03, 0.1, 0.3]

let pairIdxs = lam k.
  filter (lam p. lti p.0 p.1)
    (join (create k (lam i. create k (lam j. (i, j)))))

-- Deterministic pseudo-random pair index from the rollout state: an integer
-- hash of (age, depth, candidate slot) mod C(k,2). Same state => same picks.
let hashIdx = lam age. lam depth. lam j. lam numPairs.
  let s0 = floorfi (mulf age 33554432.) in
  let s1 = modi (addi (addi (muli s0 2654435761)
                            (muli (addi depth 1) 7919))
                      (muli (addi j 1) 40503)) 1073741789 in
  let s2 = modi (muli s1 48271) 1073741789 in
  modi s2 numPairs

-- Average-linkage clade distance over a flattened nl x nl leaf matrix.
let cladeDist = lam dm. lam nl. lam a. lam b.
  let la = getLeafIds a in
  let lb = getLeafIds b in
  let s = foldl
    (lam acc. lam i.
      foldl (lam acc. lam j. addf acc (get dm (addi (muli i nl) j))) acc lb)
    0. la in
  divf s (int2float (muli (length la) (length lb)))

-- Best (score, i, j, age, msg) for one candidate pair over the age grid.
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

-- Greedy deterministic rollout: accumulated best incremental log-weight over
-- up to `depth` further merges from the given forest.
recursive let predictW = lam q. lam dm. lam nl. lam trees. lam maxAge.
  lam depth. lam sel. lam m. lam acc.
  if eqi depth 0 then acc else
  let k = length trees in
  if lti k 2 then acc else
  let numPairs = divi (muli k (subi k 1)) 2 in
  let mm = if lti m 0 then negi m else m in
  let ps =
    if eqi sel 1 then
      -- distance-guided: likelihood-score only the m closest pairs
      let pd = map (lam p. (cladeDist dm nl (get trees p.0) (get trees p.1),
                            p.0, p.1))
                   (pairIdxs k) in
      let sorted = sort
        (lam x. lam y. if ltf x.0 y.0 then negi 1
                       else if gtf x.0 y.0 then 1 else 0) pd in
      let takeN = mini (maxi mm 1) (length sorted) in
      map (lam t. (t.1, t.2)) (slice sorted 0 takeN)
    else
    if eqi m 0 then pairIdxs k else
    if geqi mm numPairs then pairIdxs k else
    if gti m 0 then
      create mm (lam. let p = pickpair k in (mini p.0 p.1, maxi p.0 p.1))
    else
      let everyPair = pairIdxs k in
      create mm (lam j. get everyPair (hashIdx maxAge depth j numPairs)) in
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
  predictW q dm nl nt age (subi depth 1) sel m (addf acc s)
end

recursive
let clusterLookahead =
  lam q. lam dm. lam nl. lam trees. lam maxAge. lam seqLen. lam n.
  lam lookN. lam beta. lam sel. lam m.
  lam wc:WriteChannel. lam prevPsi.
  if eqi n 1 then trees else
  let pairs = pickpair n in
  let leftChild  = get trees pairs.0 in
  let rightChild = get trees pairs.1 in
  let t = assume (Exponential 10.) in
  let age = addf t maxAge in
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
  -- Prediction from the state AFTER this merge; horizon shrinks near the root.
  let nEff = mini lookN (subi n 2) in
  let psi = if lti nEff 1 then 0.
            else predictW q dm nl new_trees age nEff sel m 0. in
  let applied = addf incrW (mulf beta (subf psi prevPsi)) in
  fileWriteString wc (join ["[STEP] n=", int2string n,
               " raw=", float2string incrW,
               " psi=", float2string psi,
               " applied=", float2string applied, "\n"]);
  weight applied;
  resample;
  fileWriteString wc (join ["[POST] n=", int2string n,
               " raw=", float2string incrW, "\n"]);
  clusterLookahead q dm nl new_trees age seqLen (subi n 1) lookN beta sel m
                   wc psi
end

let modelLookahead =
  lam trees. lam seqLength. lam q. lam dm. lam nl. lam lookN. lam beta.
  lam sel. lam m. lam wc:WriteChannel. lam initWeight.
  weight initWeight;
  clusterLookahead q dm nl trees 0.0 seqLength (length trees) lookN beta
                   sel m wc 0.

mexpr

let q = [negf 1., divf 1. 3., divf 1. 3., divf 1. 3.,
 divf 1. 3., negf 1., divf 1. 3., divf 1. 3.,
 divf 1. 3., divf 1. 3., negf 1., divf 1. 3.,
 divf 1. 3., divf 1. 3., divf 1. 3., negf 1.] in
let q:Mat Float = matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64 q) in
let trees:[Tree] = buildForest data [] 0 (length data) seqLength in
let initWeight = foldl (lam acc. lam l. foldl (lam acc. lam s. if eqi s 4 then acc else addf acc (log 0.25)) acc l) 0. data in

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
let model = (lam. modelLookahead trees seqLength q dm nl lookN beta sel m wc initWeight) in
let dist = infer (BPF {particles = floorfi (string2float p), cps="partial"}) model in
fileWriteFlush wc;
fileWriteClose wc;

postProcessTree dist filenameTl filenameSp true
