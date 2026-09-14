-- Lookahead ("prediction") SMC, original weighting scheme. Dataset-agnostic:
-- everything below derives from the forest handed to modelLookahead, so this
-- file is shared by every lookahead benchmark driver (see
-- tools/templates/coalescent-original-lookahead.mc.tmpl).
-- Implements the prediction scheme for fixing myopic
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

include "coalescent-original-forced.mc"
include "../../helper/buildTree.mc"

let fmin = lam a. lam b. if ltf a b then a else b

-- Incremental log-likelihood (and node message) of merging roots a,b at age.
-- NOTE: no matTranspose here. The old form was
--   pa = matTranspose (matExpExn ...)   then   applyPRows pa m = matMulExn m (matTranspose pa)
-- i.e. transpose of a transpose. matTranspose allocates and permutes (it is not
-- a view), so that was 4 allocated no-op transposes per call -- 8940 per particle
-- at n=64. Dropping both is exact: transposition is a permutation, not arithmetic.
-- Takes the children's `total_loglikes` rather than recomputing them: they do
-- not depend on `age`, so the old form recomputed each one once per lookDelta,
-- and again for every rollout depth and step in which the same root appears.
-- Returns the node's own total as a third component so the caller can cache it
-- exactly -- reconstructing it as `s + ta + tb` would NOT be bit-identical.
-- `sw` is the per-site weight vector (all ones for an uncompressed alignment;
-- pattern counts once site compression is enabled). matMsgMergeLogLike fuses
-- what used to be two matrix products, an elementwise multiply, a matrix-vector
-- product and a log reduction into one pass, so this allocates a single L x 4
-- matrix instead of five.
-- `pm` is the transition-matrix function for the model's rate matrix, built
-- once by transitionFun: the JC69 closed form on these datasets, Owl's expm
-- otherwise. It used to be `matExpExn (matScale t q)` inline here, which put
-- two Owl expm calls -- scaling-and-squaring, several 4x4 allocations each --
-- in the innermost loop.
let mergeEval = lam pm. lam sw. lam a. lam b. lam age. lam ta. lam tb.
  let ea = pm (subf age (getAge a)) in
  let eb = pm (subf age (getAge b)) in
  match matMsgMergeLogLike (getMsg a) (getMsg b) ea eb sw with (tm, msg) in
  let s = subf tm (addf ta tb) in
  (msg, s, tm)

-- Cached total_loglikes of a forest root. Internal nodes carry their own value
-- in `lastWeight` (a free slot in this model family -- written only as 0.0 here
-- before, and read only by coalescent.mc / coalescent-dist.mc, which do not
-- include this file; stripMsg already carries it through). Leaf totals are
-- constant for the whole program and come from a table built once at startup.
let nodeTotal = lam lt:[Float]. lam t.
  match t with Node r then r.lastWeight
  else match t with Leaf l then get lt l.id
  else never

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

-- Average-linkage clade distance over a flattened nl x nl leaf matrix, from
-- leaf-id lists the caller already has. Summation order is unchanged, so the
-- floating-point result is bit-for-bit what the old cladeDist produced.
let cladeDistIds = lam dm. lam nl. lam la. lam lb.
  let s = foldl
    (lam acc. lam i.
      foldl (lam acc. lam j. addf acc (get dm (addi (muli i nl) j))) acc lb)
    0. la in
  divf s (int2float (muli (length la) (length lb)))

let cladeDist = lam dm. lam nl. lam a. lam b.
  cladeDistIds dm nl (getLeafIds a) (getLeafIds b)

-- Stable insertion into an ascending list of scored pairs. A new entry goes
-- AFTER existing equals, which is exactly where a stable sort would put it --
-- Miking's `sort` is quickSort, whose `partition` keeps relative order and
-- sends elements equal to the pivot to the right-hand side.
recursive let insByScore = lam xs. lam e.
  match xs with [] then [e]
  else match xs with [x] ++ rest then
    if ltf e.0 x.0 then cons e xs else cons x (insByScore rest e)
  else never
end

-- The `keep` closest pairs by average-linkage clade distance, in the order
-- `sort`-then-`slice 0 keep` would return them.
--
-- Scans the pairs in enumeration order maintaining a running top-`keep`
-- instead of materialising all C(k,2) of them and sorting. That drops the
-- pairIdxs allocation, the intermediate scored list and the k^2 log k^2 sort,
-- and it walks each root's leaf set once instead of once per pair it appears
-- in (getLeafIds was being called k(k-1) times per rollout step).
--
-- Measured on the calibration sweep, this O(n^3) bucket was 13% of the
-- lookahead at n=27 but 73% at n=50, and it is the term that grows with taxa.
-- Drop entries i and j (i < j) from a k-element sequence, preserving order.
let dropIdx2 = lam xs. lam i. lam j. lam k.
  join [slice xs 0 i, slice xs (addi i 1) j, slice xs (addi j 1) k]

-- An incremental k x k distance table was tried here (reuse every unchanged
-- pair across rollout depths, recompute only the k-2 distances to the new
-- parent). It is bit-exact and cuts cladeDistIds calls ~2.7x, but it MEASURED
-- SLOWER: building and filtering the table costs ~258k list allocations per
-- particle at n=64, which more than cancels the saved distance sums.
-- n=27: 17.5 s -> 18.1 s; n=64: 20.6 s -> 20.4 s. Not worth the complexity.
let closestPairs = lam dm. lam nl. lam ids. lam k. lam keep.
  recursive let loop = lam i. lam j. lam acc.
    if geqi i (subi k 1) then acc
    else if geqi j k then loop (addi i 1) (addi i 2) acc
    else
      let d = cladeDistIds dm nl (get ids i) (get ids j) in
      let ins = insByScore acc (d, i, j) in
      let acc = if gti (length ins) keep then subsequence ins 0 keep else ins in
      loop i (addi j 1) acc
  in
  map (lam t. (t.1, t.2)) (loop 0 1 [])

-- Best (score, i, j, age, msg) for one candidate pair over the age grid.
let evalPairBest = lam pm. lam sw. lam lt. lam trees. lam maxAge. lam p.
  match p with (i, j) in
  let a = get trees i in
  let b = get trees j in
  -- once per pair, not once per delta
  let ta = nodeTotal lt a in
  let tb = nodeTotal lt b in
  let age0 = addf maxAge (head lookDeltas) in
  match mergeEval pm sw a b age0 ta tb with (m0, s0, t0) in
  foldl
    (lam acc. lam d.
      let age = addf maxAge d in
      match mergeEval pm sw a b age ta tb with (m, s, t) in
      if gtf s acc.0 then (s, i, j, age, m, t) else acc)
    (s0, i, j, age0, m0, t0)
    (tail lookDeltas)

-- Greedy deterministic rollout: accumulated best incremental log-weight over
-- up to `depth` further merges from the given forest.
recursive let predictW = lam pm. lam sw. lam lt. lam dm. lam nl. lam trees. lam ids.
  lam maxAge. lam depth. lam sel. lam m. lam acc.
  if eqi depth 0 then acc else
  let k = length trees in
  if lti k 2 then acc else
  let numPairs = divi (muli k (subi k 1)) 2 in
  let mm = if lti m 0 then negi m else m in
  let ps =
    if eqi sel 1 then
      -- distance-guided: likelihood-score only the m closest pairs
      closestPairs dm nl ids k (maxi mm 1)
    else
    if eqi m 0 then pairIdxs k else
    if geqi mm numPairs then pairIdxs k else
    if gti m 0 then
      create mm (lam. let p = pickpair k in (mini p.0 p.1, maxi p.0 p.1))
    else
      let everyPair = pairIdxs k in
      create mm (lam j. get everyPair (hashIdx maxAge depth j numPairs)) in
  let first = evalPairBest pm sw lt trees maxAge (head ps) in
  let best = foldl
    (lam bacc. lam p.
      let cand = evalPairBest pm sw lt trees maxAge p in
      if gtf cand.0 bacc.0 then cand else bacc)
    first (tail ps) in
  match best with (s, i, j, age, msg, tmsg) in
  let parent = Node {age=age, msg=msg, left=get trees i, right=get trees j,
                     lastWeight=tmsg} in
  let nt = join [slice trees 0 i, slice trees (addi i 1) j,
                 slice trees (addi j 1) k, [parent]] in
  -- The parent's leaf ids are exactly join [ids_i, ids_j] -- the same list
  -- getLeafIds would build, in the same order -- so threading them keeps
  -- cladeDistIds' summation order identical while avoiding a full re-walk of
  -- every unchanged root at each depth (17 567 node visits per particle at n=64).
  let nids = snoc (dropIdx2 ids i j k) (join [get ids i, get ids j]) in
  predictW pm sw lt dm nl nt nids age (subi depth 1) sel m (addf acc s)
end

recursive
let clusterLookahead =
  lam pm. lam sw. lam lt. lam dm. lam nl. lam trees. lam ids. lam maxAge. lam seqLen. lam n.
  lam lookN. lam beta. lam sel. lam m.
  lam wc:WriteChannel. lam prevPsi.
  if eqi n 1 then trees else
  let pairs = pickpair n in
  let leftChild  = get trees pairs.0 in
  let rightChild = get trees pairs.1 in
  let t = assume (Exponential 10.) in
  let age = addf t maxAge in
  match mergeEval pm sw leftChild rightChild age
          (nodeTotal lt leftChild) (nodeTotal lt rightChild)
    with (node_msg, incrW, node_total) in
  -- The children leave the forest here for good; `stripMsg` drops their
  -- partial-likelihood matrices. NOTE: the rollout parent inside predictW is
  -- deliberately NOT stripped -- its children are live forest roots that stay
  -- reachable through `trees` regardless, so stripping there would allocate a
  -- node per candidate and save nothing.
  let parent = Node {age=age, msg=node_msg, left=stripMsg leftChild, right=stripMsg rightChild,
                     lastWeight=node_total} in
  let lo = mini pairs.0 pairs.1 in
  let hi = maxi pairs.0 pairs.1 in
  let new_trees = join ([slice trees 0 lo, slice trees (addi lo 1) hi,
                         slice trees (addi hi 1) n, [parent]]) in
  let new_ids = join ([slice ids 0 lo, slice ids (addi lo 1) hi,
                       slice ids (addi hi 1) n,
                       [join [get ids pairs.0, get ids pairs.1]]]) in
  -- Prediction from the state AFTER this merge; horizon shrinks near the root.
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
  clusterLookahead pm sw lt dm nl new_trees new_ids age seqLen (subi n 1) lookN beta sel m
                   wc psi
end

let modelLookahead =
  lam trees. lam seqLength. lam q. lam dm. lam nl. lam lookN. lam beta.
  lam sel. lam m. lam wc:WriteChannel. lam initWeight. lam lt:[Float].
  lam sw:ExtArr Float.
  -- Chosen once, outside the particle loop: this is in the model prefix that
  -- runs before the first assume, so every particle shares the closure.
  let pm = transitionFun q in
  weight initWeight;
  clusterLookahead pm sw lt dm nl trees (map getLeafIds trees) 0.0 seqLength
                   (length trees) lookN beta sel m wc 0.

