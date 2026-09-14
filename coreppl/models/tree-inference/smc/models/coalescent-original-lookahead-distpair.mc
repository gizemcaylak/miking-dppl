-- Lookahead ("prediction") SMC with a distance-informed PAIR proposal.
--
-- This combines the two distance mechanisms that were previously separate, and
-- they act at different points:
--
--   * `sel = 1` (from coalescent-original-lookahead.mc) uses distance to decide
--     which candidate pairs the ROLLOUT bothers to likelihood-score -- the m
--     closest by average-linkage clade distance instead of all C(k,2). It does
--     not change what the particle actually does, only what psi predicts.
--
--   * the pair PROPOSAL here uses distance to decide which pair the particle
--     actually merges, drawing from a distance-informed categorical instead of
--     uniformly, with the importance correction back to the uniform prior.
--
--   * the age PROPOSAL is switched by `kShape`:
--       kShape <= 0  -- draw the age from the prior `Exponential 10.` with no
--                       correction. This is the distpair ablation exactly.
--       kShape >  0  -- draw from Gamma(kShape, theta) with theta set from the
--                       pair's Hamming count, and correct back to the prior.
--
-- Everything else -- mergeEval, the psi telescoping, closestPairs, the [STEP]
-- and [POST] traces -- is inherited unchanged from the plain lookahead model.

include "coalescent-original-lookahead.mc"
include "../../helper/pairdist.mc"

-- Proposal kernel, copied from coalescent-original-dist.mc rather than included
-- so that this file does not also pull in that model's own `cluster`/`model`.
-- The `c = 0` branch is the identical-sequence fix: c = 0 makes x = 0, so
-- log1mexp x is log 0 = -inf and `c * -inf` is NaN, which propagates through
-- logSumExp and kills categoricalSample. The limit as c -> 0 is 0.
let log1mexpLA = lam x. if ltf x 1e-6 then log x else log (subf 1. (exp (negf x)))
let log1pLA = lam u. log (addf 1. u)
let logProposeFunLA = lam sharp. lam seqLenF. lam c.
  let x = mulf (divf 4. 3.) (divf c seqLenF) in
  let termDiff = if eqf c 0. then 0.
                 else mulf (mulf c sharp) (log1mexpLA x) in
  let termSame = mulf (mulf (subf seqLenF c) sharp) (log1pLA (mulf 3. (exp (negf x)))) in
  addf termDiff termSame

-- Draw the merge pair from the distance-informed categorical and correct back
-- to the uniform pair prior. The net weight contribution is
--   logU - log q[idx]
-- applied here as `cancel (observe ...)` (removes log q[idx]) plus
-- `weight logU` (adds log(1/#pairs)).
--
-- `eps` is a DEFENSIVE MIXTURE on the proposal: q = (1-eps)*p + eps*uniform.
-- Without it (eps = 0) the weight is (1/K)/p_idx, and p_idx is unbounded below
-- -- on data27 step 1 the least likely of the 351 pairs has p = 2e-8, so its
-- weight is 1.4e5. E[w] = 1 (the estimator is unbiased either way) but
-- E[w^2] = 3.97e3 PER STEP, compounding over 26 steps. That is an
-- infinite-variance-in-practice importance sampler, and the failure is worse
-- than noise: a rare huge proposal weight belongs to a pair the distance
-- heuristic rejected, so the hijacking particle also carries a poor likelihood,
-- and it dominates resampling. Bigger N samples that tail more often, which is
-- how logZ can get WORSE with more particles.
--
-- The mixture bounds the weight by 1/eps, since q_idx >= eps/K:
--   eps    max w     E[w^2]
--   0      1.4e5     3.97e3
--   0.05   20        17.0
--   0.1    10        8.94
--   0.2    5         4.64
-- E[w] stays exactly 1 for every eps, so this trades a little proposal
-- sharpness for a finite variance and changes no expectation.
let proposeDistPair = lam d. lam partitions. lam f. lam n. lam eps.
  match pairCalcP partitions n d f with (idxPairs, pairSets, p) in
  let u = divf 1. (int2float (length p)) in
  let q =
    if gtf eps 0. then
      map (lam pi. addf (mulf (subf 1. eps) pi) (mulf eps u)) p
    else p in
  let pairU = assume (TreeInferenceCategorical q pairSets) in
  cancel (observe pairU (TreeInferenceCategorical q pairSets));
  let logU = log u in
  weight logU;
  let idx = indexOfUnion pairSets pairU in
  let idxPair = get idxPairs idx in
  let i = idxPair.0 in
  let j = idxPair.1 in
  let lo = mini i j in
  let hi = maxi i j in
  let partitionsNew =
    join ([ slice partitions 0 lo,
            slice partitions (addi lo 1) hi,
            slice partitions (addi hi 1) n,
            [partUnion (get partitions i) (get partitions j)] ]) in
  (idxPair, partitionsNew, newDistanceMatrix n d idxPair)

-- ---------------------------------------------------------------------------
-- Narrow exchange: MCMC rejuvenation of the TOPOLOGY.
--
-- Measured motivation: on data27 the SMC does not merely collapse, it collapses
-- onto the WRONG tree. Its best particle scores lnL -7893.8 where MrBayes'
-- tree scores -6971.0 (an independent Felsenstein scorer reproduces MrBayes'
-- own LnL column to 4 decimals), and it recovers 1 of the 25 clades MrBayes
-- supports at pp > 0.5. No proposal fixes this: neighbour-joining on these
-- distances recovers only 6/25 whether or not they are JC-corrected, and
-- ranking candidate pairs by their actual merge likelihood is no better than
-- raw Hamming (true-cherry median rank 63/351 vs 61/351). Pairwise information
-- simply does not identify this tree, so the sampler has to be able to move
-- AFTER building.
--
-- The tree is ultrametric and ranked (leaves at age 0, node ages increasing
-- with merge order), so the move is BEAST-style narrow exchange, not MrBayes'
-- unrooted NNI/SPR:
--
--     before:  R(age_R) = [ A(age_A) = [C, D] , B ]
--     after:   R(age_R) = [ A(age_A) = [B, D] , C ]
--
-- ages stay attached to their positions. Three things make the accept ratio
-- what it is:
--
--  * PRIOR RATIO = 1. The age prior is a product of Exponential increments and
--    depends only on the ages, which the move leaves alone; the topology prior
--    is uniform over ranked histories (pairs are drawn uniformly, and the
--    distance proposal is corrected back to uniform in proposeDistPair), and
--    each ranked tree has exactly one merge order. So neither factor moves.
--  * HASTINGS. The move is NOT symmetric: it is legal only when
--    age(B) < age(A), while the reverse is always legal because C was A's
--    child. The correction is |V(x)| / |V(x')| over the legal-move sets, both
--    enumerated exactly.
--  * PSI. After `resample` the particles represent the psi-twisted target
--    gamma_k * exp(beta*psi_k), so a kernel invariant for gamma_k alone would
--    move them to the wrong distribution. One predictW per proposal.
--
-- Likelihood ratio is just the difference of the root's `lastWeight`, which
-- holds total_loglikes of that node, since only one root changes.

-- A move is (root index, which child of the root plays A, which child of A
-- moves up). Legal iff A is internal, age(B) < age(A), and the messages the
-- swap reads are still live -- the keepDepth window is finite, and after a move
-- the rearranged nodes sit at different depths than when it was applied.
let legalMoves = lam trees.
  join (mapi (lam k. lam t.
    match t with Node r then
      join (map (lam side.
        let av = if eqi side 0 then r.left else r.right in
        let bv = if eqi side 0 then r.right else r.left in
        match av with Node ra then
          if ltf (getAge bv) (getAge av) then
            if hasMsg bv then
              if hasMsg ra.left then
                if hasMsg ra.right then [(k, side, 0), (k, side, 1)] else []
              else [] else []
          else []
        else []) [0, 1])
    else []) trees)

-- Rebuild root `k` with the swap applied. Two mergeEvals: the inner node from
-- (B, D) at age_A, then the root from (A', C) at age_R.
let applyExchange = lam pm. lam sw. lam lt. lam trees. lam mv.
  match mv with (k, side, g) in
  match get trees k with Node r in
  let av = if eqi side 0 then r.left else r.right in
  let bv = if eqi side 0 then r.right else r.left in
  match av with Node ra in
  let up   = if eqi g 0 then ra.left else ra.right in   -- moves up beside the root
  let stay = if eqi g 0 then ra.right else ra.left in   -- stays with B under A
  match mergeEval pm sw bv stay ra.age (nodeTotal lt bv) (nodeTotal lt stay)
    with (msgA, _, totA) in
  let a2 = Node {age = ra.age, msg = msgA, left = bv, right = stay, lastWeight = totA} in
  match mergeEval pm sw a2 up r.age totA (nodeTotal lt up) with (msgR, _, totR) in
  (Node {age = r.age, msg = msgR, left = a2, right = up, lastWeight = totR}, totR)

-- `ids` is unchanged by the move: a narrow exchange rearranges within one root
-- and never alters any root's leaf set, so predictW can reuse it.
let narrowExchange =
  lam pm. lam sw. lam lt. lam dm. lam nl. lam ids. lam maxAge.
  lam nEff. lam sel. lam m. lam beta. lam nMoves.
  recursive let loop = lam i. lam trees. lam psi. lam nAcc. lam nProp.
    if eqi i 0 then (trees, psi, nAcc, nProp) else
    let mvs = legalMoves trees in
    let nv = length mvs in
    if eqi nv 0 then (trees, psi, nAcc, nProp) else
    let u = assume (UniformDiscrete 0 (subi nv 1)) in
    let mv = get mvs u in
    match mv with (k, _, _) in
    match applyExchange pm sw lt trees mv with (r2, totR) in
    let trees2 = set trees k r2 in
    let nv2 = length (legalMoves trees2) in
    let psi2 = if lti nEff 1 then 0.
               else predictW pm sw lt dm nl trees2 ids maxAge nEff sel m 0. in
    let logAcc =
      addf (subf totR (nodeTotal lt (get trees k)))
        (addf (mulf beta (subf psi2 psi))
              (subf (log (int2float nv)) (log (int2float nv2)))) in
    let v = assume (Uniform 0. 1.) in
    if ltf (log v) logAcc then loop (subi i 1) trees2 psi2 (addi nAcc 1) (addi nProp 1)
    else loop (subi i 1) trees psi nAcc (addi nProp 1)
  in loop nMoves

recursive
let clusterLookaheadDistPair =
  lam pm. lam sw. lam lt. lam dm. lam nl. lam trees. lam ids. lam partitions. lam d.
  lam maxAge. lam seqLen. lam n.
  lam lookN. lam beta. lam sel. lam m. lam kShape. lam eps. lam rjTopo.
  lam wc:WriteChannel. lam prevPsi.
  if eqi n 1 then trees else
  let seqLenF = int2float seqLen in
  -- Proposal sharpness: 1/sd of the CURRENT pairwise distances, recomputed each
  -- step because newDistanceMatrix changes them. Falls back to 4/L when every
  -- distance is equal. Named `sharp`, not `beta` -- `beta` is already the psi
  -- weighting in this model, and the two are unrelated.
  let dVals = flattenSymmetricFlatArr n d (lam x. x) in
  let dMean = divf (foldl (lam a. lam v. addf a v.1) 0.0 dVals)
                   (int2float (length dVals)) in
  let dVar = divf (foldl (lam a. lam v.
                     addf a (mulf (subf v.1 dMean) (subf v.1 dMean))) 0.0 dVals)
                  (int2float (length dVals)) in
  let sharp = if gtf dVar 1e-10 then divf 1.0 (sqrt dVar) else divf 4.0 seqLenF in
  let logf2 = logProposeFunLA sharp seqLenF in
  match proposeDistPair d partitions logf2 n eps with (pairs, newPartitions, dNew) in
  let leftChild  = get trees pairs.0 in
  let rightChild = get trees pairs.1 in
  -- Age increment. With kShape > 0 it is proposed from a Gamma whose scale comes
  -- from this pair's Hamming count c: the implied divergence is c/L, the deeper
  -- child has already used up (a1 - a2) of it, and what remains is split between
  -- the two branches. `cancel (observe ...)` removes the proposal density and
  -- `observe t (Exponential 10.)` puts the prior back, so the target is
  -- unchanged and only the sampling distribution differs.
  let t =
    if gtf kShape 0. then
      let aL = getAge leftChild in
      let aR = getAge rightChild in
      let a1 = if gtf aL aR then aL else aR in
      let a2 = if gtf aL aR then aR else aL in
      let c = dGet d n pairs.0 pairs.1 in
      -- theta is floored at the PRIOR's scale (1/10), not at 1e-3.
      -- The importance weight is p(t)/q(t) with p = Exponential(10) and
      -- q = Gamma(kShape, theta). For large t, p decays like e^(-t/0.1) and q
      -- like e^(-t/theta), so theta < 0.1 gives q a LIGHTER tail than p and the
      -- weight ratio is unbounded -- an infinite-variance importance sampler.
      -- That shows up as logZ that does not improve monotonically with N,
      -- because the estimate is dominated by rare enormous weights. Flooring at
      -- the prior scale makes the ratio bounded and costs only the informed
      -- scale on the very closest pairs, where theta was tiny anyway.
      let priorScale = 0.1 in
      let theta = maxf (divf (subf (divf c seqLenF) (subf a1 a2)) 2.0) priorScale in
      let t = assume (Gamma kShape theta) in
      cancel (observe t (Gamma kShape theta));
      observe t (Exponential 10.0);
      t
    else assume (Exponential 10.) in
  let age = addf t maxAge in
  match mergeEval pm sw leftChild rightChild age
          (nodeTotal lt leftChild) (nodeTotal lt rightChild)
    with (node_msg, incrW, node_total) in
  -- Narrow exchange reads the root's children AND grandchildren, so when it is
  -- enabled the retention window widens from 1 to 2 levels. Gated on rjTopo so
  -- the default path keeps the original memory profile.
  let shrink = if gti rjTopo 0 then keepDepth 2 else stripMsg in
  let parent = Node {age=age, msg=node_msg, left=shrink leftChild, right=shrink rightChild,
                     lastWeight=node_total} in
  let lo = mini pairs.0 pairs.1 in
  let hi = maxi pairs.0 pairs.1 in
  -- hoisted so a rejuvenation move can rebuild the forest for a candidate parent
  let mkForest = lam par.
    join ([slice trees 0 lo, slice trees (addi lo 1) hi,
           slice trees (addi hi 1) n, [par]]) in
  let new_trees = mkForest parent in
  let new_ids = join ([slice ids 0 lo, slice ids (addi lo 1) hi,
                       slice ids (addi hi 1) n,
                       [join [get ids pairs.0, get ids pairs.1]]]) in
  let nEff = mini lookN (subi n 2) in
  let psi = if lti nEff 1 then 0.
            else predictW pm sw lt dm nl new_trees new_ids age nEff sel m 0. in
  let applied = addf incrW (mulf beta (subf psi prevPsi)) in
  fileWriteString wc (join ["[STEP] n=", int2string n,
               " raw=", float2string incrW,
               " psi=", float2string psi,
               " applied=", float2string applied, "\n"]);
  weight applied;
  resample;
  fileWriteString wc (join ["[POST] n=", int2string n,
               " raw=", float2string incrW, "\n"]);
  match
    (if gti rjTopo 0 then
       match narrowExchange pm sw lt dm nl new_ids age nEff sel m beta rjTopo
               new_trees psi 0 0
         with (t2, psi2, nAcc, nProp) in
       fileWriteString wc (join ["[MOVE] n=", int2string n,
                    " acc=", int2string nAcc, "/", int2string nProp, "\n"]);
       (t2, psi2)
     else (new_trees, psi))
    with (fwd_trees, fwd_psi) in
  clusterLookaheadDistPair pm sw lt dm nl fwd_trees new_ids newPartitions dNew
                   age seqLen (subi n 1) lookN beta sel m kShape eps rjTopo wc fwd_psi
end

let modelLookaheadDistPair =
  lam trees. lam seqLength. lam q. lam dm. lam nl. lam lookN. lam beta.
  lam sel. lam m. lam kShape. lam eps. lam rjTopo. lam wc:WriteChannel. lam initWeight. lam lt:[Float].
  lam sw:ExtArr Float. lam partitions. lam dFlat.
  let pm = transitionFun q in
  weight initWeight;
  clusterLookaheadDistPair pm sw lt dm nl trees (map getLeafIds trees) partitions dFlat
                   0.0 seqLength (length trees) lookN beta sel m kShape eps rjTopo wc 0.
