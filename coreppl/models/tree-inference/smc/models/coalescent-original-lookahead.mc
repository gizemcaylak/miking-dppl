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
-- age increments (pruning likelihood), and take the best merge. The
-- candidates are the m closest pairs by average-linkage Hamming distance (leaf
-- matrix computed once at startup; Fredrik's distance-guided predictor): m = 1
-- merges the closest pair outright, larger m likelihood-scores m candidates.
-- (Earlier candidate rules -- a full sweep over every pair, m uniformly random
-- pairs, m state-hashed pairs -- were removed on 2026-09-26: the distance rule
-- replaced all of them. They are in the git history.)
--
-- cache = 1 MEMOISES psi across particles: the rollout starts from the new
-- node at a BINNED age (the sampled increment snapped to 3^k), so every
-- particle that made the same merge from the same parent into the same age
-- bin shares one psi, computed once. After resampling most particles are
-- clones of a few parents, so this cuts the rollouts per step from N to about
-- (parents x pairs x bins). psi stays a deterministic function of the
-- particle's path, so the estimator stays unbiased; only psi's accuracy
-- changes. Measured at N = 10k: primates lookN=3 m=2 and data27 lookN=3 m=2 /
-- lookN=99 m=1 match cache = 0 within noise at ~4-8x less wall time. Dropping
-- the age altogether (tried) is fine on primates but much noisier on data27.
--
-- tail > 0 extends every rollout: after its lookN-step window (m candidates
-- per merge) it continues to the root with `tail` candidates per merge -- a
-- careful window near the decision plus a cheaper completion, so the rollout
-- never stops halfway through a cost-then-payoff sequence (the "bootstrapped
-- window edge"; tail = 0 is the plain window).
--
-- ages = 1 scales the rollout's merge ages to the data instead of stepping the
-- fixed lookDeltas: an imagined merge of clades A, B tries the ages
-- max(maxAge + 1e-6, h * c), c in dataAgeC, where h = half the mean JC distance
-- between A's and B's leaves. On data27 the posterior age step per merge is
-- ~0.0016, 6x below the smallest lookDelta, so with fixed deltas every imagined
-- future is forced old and the cost of merging a young cherry late is invisible
-- to psi; with data-scaled ages it shows up. (Forced MrBayes topology, N=10k:
-- gap -196 -> -14 nats.) ages = 0 is the fixed-delta rollout.
--
-- moves = K > 0 adds K MrBayes-style node-slider moves per particle after each
-- resampling (resample-move): a forest root's age slides in a reflecting window
-- (lower bound its oldest child; upper bound the oldest age unless it is the
-- oldest node), accepted by Metropolis-Hastings on likelihood x prior
-- (10^k e^(-10 maxAge)) x e^(beta psi). The move must see psi as a function of
-- the current forest, so it needs cache = 0 (the driver refuses cache = 1).
--
-- topo = K > 0 adds K MrBayes-style topology moves per particle after each
-- resampling, each an NNI or an SPR with probability 1/2 (see topoK below);
-- MH on likelihood x e^(beta psi) x Hastings. The prior of a forest does not
-- depend on its topology and these moves leave maxAge unchanged, so no prior
-- term enters. Like `moves`, it needs cache = 0.
--
-- Any psi stays CORRECT: the realized psi credited at step k is the value
-- debited at step k+1, so the telescoping (and the logZ estimator's
-- unbiasedness) holds for any predictor; (lookN, m, cache) trade protection
-- for cost.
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

-- JC69 distance from a proportion of differing sites (saturated pairs capped).
let jcDist = lam p.
  if geqf p 0.74 then 5. else negf (mulf 0.75 (log (subf 1. (divf (mulf 4. p) 3.))))

-- Multiples of the distance-based height tried per imagined merge (ages = 1).
let dataAgeC = [0.8, 1.0, 1.3, 1.7]

-- As evalPairBest, but over data-scaled ages (see ages = 1 above). dmJ is the
-- flattened nl x nl JC distance matrix.
let evalPairData = lam pm. lam sw. lam lt. lam dmJ. lam nl. lam trees. lam ids. lam maxAge. lam p.
  match p with (i, j) in
  let a = get trees i in
  let b = get trees j in
  let ta = nodeTotal lt a in
  let tb = nodeTotal lt b in
  let hstar = mulf 0.5 (cladeDistIds dmJ nl (get ids i) (get ids j)) in
  let floorAge = addf maxAge 1e-6 in
  let ages = map (lam c. let h = mulf hstar c in if gtf h floorAge then h else floorAge) dataAgeC in
  let age0 = head ages in
  match mergeEval pm sw a b age0 ta tb with (m0, s0, t0) in
  foldl
    (lam acc. lam age.
      match mergeEval pm sw a b age ta tb with (m, s, t) in
      if gtf s acc.0 then (s, i, j, age, m, t) else acc)
    (s0, i, j, age0, m0, t0)
    (tail ages)

-- Greedy deterministic rollout: accumulated best incremental log-weight over
-- up to `depth` further merges from the given forest, scoring the m closest
-- pairs per merge; then, if tailM > 0, on to the root scoring tailM per merge.
-- dmJ = [] steps the fixed lookDeltas; otherwise ages are data-scaled (ages = 1).
recursive let predictW = lam pm. lam sw. lam lt. lam dm. lam dmJ. lam nl. lam trees. lam ids.
  lam maxAge. lam depth. lam m. lam tailM. lam acc.
  let k = length trees in
  if lti k 2 then acc else
  if eqi depth 0 then
    if gti tailM 0 then predictW pm sw lt dm dmJ nl trees ids maxAge (subi k 1) tailM 0 acc
    else acc
  else
  -- likelihood-score only the m closest pairs
  let ps = closestPairs dm nl ids k (maxi m 1) in
  let evalP = if null dmJ then evalPairBest pm sw lt trees maxAge
              else evalPairData pm sw lt dmJ nl trees ids maxAge in
  let first = evalP (head ps) in
  let best = foldl
    (lam bacc. lam p.
      let cand = evalP p in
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
  predictW pm sw lt dm dmJ nl nt nids age (subi depth 1) m tailM (addf acc s)
end

-- cache = 1 psi cache. Particles are propagated one at a time within a step
-- (smc-bpf/runtime.mc), so one process-wide table serves them all. CorePPL's
-- CFA rejects the ref/Map/tensor intrinsics, so the table is an
-- open-addressing hash table in a preallocated float ExtArr, one slot =
--   [step n, prevPsi, maxAge, root-age sum, pair a, pair b, age bin, psi].
-- The parent is fingerprinted by (prevPsi, maxAge, sum of root ages): clones
-- of a parent share all three bit for bit, and the ages are continuous draws,
-- so distinct parents do not share a key. A slot only counts if its step tag
-- equals the current root count n, so the next step invalidates the table
-- without clearing it. If the probe runs long, psi is computed without
-- caching -- the same value, so still correct.
-- psiStats = [step, lookups, keys] of the step in progress, written to the
-- steps trace as "[CACHE] n=.. keys=.. lookups=.." when the step changes.
let psiSlots = 131072
let psiSlotSize = 8
let psiProbeLimit = 64
let psiBinRatio = 3.
let psiTab : ExtArr Float =
  let t = extArrMakeUninit extArrKindFloat64 (muli psiSlotSize psiSlots) in extArrFill t 0.; t
let psiStats : ExtArr Int =
  let t = extArrMakeUninit extArrKindInt 3 in extArrFill t 0; t

let fracBits = lam x. lam scale.
  let y = mulf x scale in floorfi (mulf (subf y (int2float (floorfi y))) 1048576.)

let psiHash = lam prevPsi. lam maxAge. lam ageSum. lam a. lam b. lam bin.
  let h = addi (addi (addi (muli (fracBits maxAge 1e6) 31) (muli (fracBits prevPsi 1.) 17))
                     (addi (muli (fracBits ageSum 1e6) 13) (muli a 7919)))
               (addi (muli b 104729) (muli bin 15485863)) in
  modi (if lti h 0 then negi h else h) psiSlots

let minLeafId = lam ids : [Int]. foldl mini (head ids) (tail ids)

-- psi for this particle: parent forest `trees`, merged pair (lo, hi), new node
-- at the binned version of the particle's sampled age `age`.
let psiMemo = lam pm. lam sw. lam lt. lam dm. lam dmJ. lam nl. lam trees. lam ids. lam new_ids.
  lam maxAge. lam age. lam prevPsi. lam n. lam lo. lam hi. lam nEff. lam m. lam tailM.
  lam wc:WriteChannel.
  (if neqi (extArrGetExn psiStats 0) n then
     (if gti (extArrGetExn psiStats 0) 0 then
        fileWriteString wc (join ["[CACHE] n=", int2string (extArrGetExn psiStats 0),
                                  " keys=", int2string (extArrGetExn psiStats 2),
                                  " lookups=", int2string (extArrGetExn psiStats 1), "\n"])
      else ());
     extArrSetExn psiStats 0 n; extArrSetExn psiStats 1 0; extArrSetExn psiStats 2 0
   else ());
  extArrSetExn psiStats 1 (addi (extArrGetExn psiStats 1) 1);
  let a0 = minLeafId (get ids lo) in
  let b0 = minLeafId (get ids hi) in
  let a = int2float (mini a0 b0) in
  let b = int2float (maxi a0 b0) in
  let nf = int2float n in
  let ageSum = foldl (lam acc. lam t. addf acc (getAge t)) 0. trees in
  let bin = roundfi (divf (log (subf age maxAge)) (log psiBinRatio)) in
  let binf = int2float bin in
  let compute = lam.
    let a2 = addf maxAge (exp (mulf binf (log psiBinRatio))) in
    let l = get trees lo in
    let r = get trees hi in
    match mergeEval pm sw l r a2 (nodeTotal lt l) (nodeTotal lt r) with (msg, _, tmsg) in
    let node = Node {age=a2, msg=msg, left=l, right=r, lastWeight=tmsg} in
    let trees2 = join [slice trees 0 lo, slice trees (addi lo 1) hi,
                       slice trees (addi hi 1) n, [node]] in
    predictW pm sw lt dm dmJ nl trees2 new_ids a2 nEff m tailM 0. in
  let at = lam o. lam i. extArrGetExn psiTab (addi o i) in
  recursive let probe = lam slot. lam tries.
    if geqi tries psiProbeLimit then compute () else
    let o = muli psiSlotSize slot in
    if neqf (at o 0) nf then
      -- empty for this step: compute, store, count the new key
      let v = compute () in
      iteri (lam i. lam x. extArrSetExn psiTab (addi o i) x)
            [nf, prevPsi, maxAge, ageSum, a, b, binf, v];
      extArrSetExn psiStats 2 (addi (extArrGetExn psiStats 2) 1);
      v
    else if and (and (and (eqf (at o 1) prevPsi) (eqf (at o 2) maxAge)) (eqf (at o 3) ageSum))
                (and (and (eqf (at o 4) a) (eqf (at o 5) b)) (eqf (at o 6) binf)) then
      at o 7
    else probe (modi (addi slot 1) psiSlots) (addi tries 1)
  in
  probe (psiHash prevPsi maxAge ageSum (floorfi a) (floorfi b) bin) 0

-- A merged root keeps its children's messages when moves > 0, so the slider can
-- re-merge them at a new age; deeper levels are still stripped.
let stripKids = lam t.
  match t with Node r then
    Node {age = r.age, msg = r.msg, left = stripMsg r.left, right = stripMsg r.right,
          lastWeight = r.lastWeight}
  else t

recursive let reflectIn = lam x. lam lo. lam up.
  if ltf x lo then reflectIn (subf (mulf 2. lo) x) lo up
  else if gtf x up then reflectIn (subf (mulf 2. up) x) lo up
  else x
end

-- psi as a function of the forest state (the uncached predictor).
let psiState = lam pm. lam sw. lam lt. lam dm. lam dmJ. lam nl. lam trees. lam ids.
  lam maxAge. lam nEff. lam m. lam tailM.
  if lti nEff 1 then 0. else predictW pm sw lt dm dmJ nl trees ids maxAge nEff m tailM 0.

-- K node-slider moves; returns (trees, maxAge, psi). The window is half the
-- oldest age among the OTHER roots, so it does not depend on the moved node.
recursive let slideK = lam pm. lam sw. lam lt. lam dm. lam dmJ. lam nl. lam trees. lam ids.
  lam maxAge. lam psi. lam nEff. lam m. lam tailM. lam beta. lam k.
  if eqi k 0 then (trees, maxAge, psi) else
  let n = length trees in
  let internal = filter (lam i. match get trees i with Node _ then true else false)
                        (create n (lam i. i)) in
  if null internal then (trees, maxAge, psi) else
  let ci = assume (UniformDiscrete 0 (subi (length internal) 1)) in
  let i = get internal ci in
  match get trees i with Node r in
  let others = foldl (lam acc. lam j. if eqi j i then acc else
                        let aj = getAge (get trees j) in if gtf aj acc then aj else acc)
                     0. (create n (lam j. j)) in
  let isOldest = geqf r.age maxAge in
  let lo = let al = getAge r.left in let ar = getAge r.right in if gtf al ar then al else ar in
  let base = if isOldest then (if gtf others lo then others else lo) else maxAge in
  let w = mulf 0.5 base in
  let d = assume (Uniform (negf (mulf 0.5 w)) (mulf 0.5 w)) in
  let up = if isOldest then 1e300 else maxAge in
  let u = reflectIn (addf r.age d) lo up in
  match mergeEval pm sw r.left r.right u (nodeTotal lt r.left) (nodeTotal lt r.right)
    with (msg2, _, t2) in
  let node2 = Node {age = u, msg = msg2, left = r.left, right = r.right, lastWeight = t2} in
  let trees2 = set trees i node2 in
  let max2 = if isOldest then (if gtf others u then others else u) else maxAge in
  let psi2 = psiState pm sw lt dm dmJ nl trees2 ids max2 nEff m tailM in
  let logA = addf (subf t2 r.lastWeight)
                  (addf (mulf (negf 10.) (subf max2 maxAge)) (mulf beta (subf psi2 psi))) in
  let a = assume (Uniform 0. 1.) in
  if ltf (log a) logA then slideK pm sw lt dm dmJ nl trees2 ids max2 psi2 nEff m tailM beta (subi k 1)
  else slideK pm sw lt dm dmJ nl trees ids maxAge psi nEff m tailM beta (subi k 1)
end

-- ---------------------------------------------------------------------------
-- Topology moves (topo = K). Trees are addressed by paths ([0 = left, 1 = right]
-- from a forest root). A move changes structure only; the affected roots are
-- then rebuilt bottom-up from leaf messages (stripped internal nodes keep their
-- ages), and everything below the root (below its children when the slider is
-- on) is stripped again.

recursive let stripDeep = lam t.
  match t with Node r then
    Node {age = r.age, msg = noMsg, left = stripDeep r.left, right = stripDeep r.right,
          lastWeight = r.lastWeight}
  else t
end

recursive let rebuildAll = lam pm. lam sw. lam lt. lam t.
  match t with Node r then
    let l = rebuildAll pm sw lt r.left in
    let rr = rebuildAll pm sw lt r.right in
    match mergeEval pm sw l rr r.age (nodeTotal lt l) (nodeTotal lt rr) with (msg, _, tot) in
    Node {age = r.age, msg = msg, left = l, right = rr, lastWeight = tot}
  else t
end

-- Rebuild a forest root; keep the root's message (and its children's when the
-- slider needs them), strip the rest.
let rebuildRoot = lam pm. lam sw. lam lt. lam keepKids. lam t.
  match rebuildAll pm sw lt t with Node r then
    let kid = lam c. if keepKids then
                       (match c with Node cr then
                          Node {age = cr.age, msg = cr.msg, left = stripDeep cr.left,
                                right = stripDeep cr.right, lastWeight = cr.lastWeight}
                        else c)
                     else stripDeep c in
    Node {age = r.age, msg = r.msg, left = kid r.left, right = kid r.right, lastWeight = r.lastWeight}
  else t

recursive let subAt = lam t. lam path.
  if null path then t else
  match t with Node r then subAt (if eqi (head path) 0 then r.left else r.right) (tail path)
  else never
end

recursive let replaceAt = lam t. lam path. lam s.
  if null path then s else
  match t with Node r then
    if eqi (head path) 0 then
      Node {age = r.age, msg = r.msg, left = replaceAt r.left (tail path) s, right = r.right,
            lastWeight = r.lastWeight}
    else
      Node {age = r.age, msg = r.msg, left = r.left, right = replaceAt r.right (tail path) s,
            lastWeight = r.lastWeight}
  else never
end

-- All node paths of a tree, root first.
recursive let allPaths = lam t. lam prefix.
  match t with Node r then
    join [[prefix], allPaths r.left (snoc prefix 0), allPaths r.right (snoc prefix 1)]
  else [prefix]
end

let isNode = lam t. match t with Node _ then true else false
let initP = lam p. subsequence p 0 (subi (length p) 1)
let lastP = lam p. get p (subi (length p) 1)

-- NNI (clock): A internal non-root with parent P; B = A's sibling; swap B with
-- A's child g (the child moves up beside A). Legal iff age(B) < age(A).
let nniMoves = lam trees.
  join (mapi (lam k. lam t.
    join (map (lam p.
      if null p then [] else
      let a = subAt t p in
      if not (isNode a) then [] else
      let b = subAt t (snoc (initP p) (subi 1 (lastP p))) in
      if ltf (getAge b) (getAge a) then [(k, p, 0), (k, p, 1)] else [])
      (allPaths t []))) trees)

let applyNNI = lam trees. lam mv.
  match mv with (k, p, g) in
  let t = get trees k in
  match subAt t p with Node ra in
  let pp = initP p in
  match subAt t pp with Node rp in
  let b = subAt t (snoc pp (subi 1 (lastP p))) in
  let up = if eqi g 0 then ra.left else ra.right in
  let stay = if eqi g 0 then ra.right else ra.left in
  let a2 = Node {age = ra.age, msg = noMsg, left = b, right = stay, lastWeight = 0.} in
  let p2 = Node {age = rp.age, msg = noMsg, left = a2, right = up, lastWeight = 0.} in
  (k, replaceAt t pp p2)

-- SPR (clock): prune the subtree X at a node of depth >= 2 (its parent P is not a
-- root); P is removed and X's sibling Y takes its place. Regraft X on a non-root
-- edge u -> v of any root with age(u) > age(X), at a new node of age uniform on
-- (max(age X, age v), age u). Roots and maxAge never change.
let prunable = lam trees.
  join (mapi (lam k. lam t.
    join (map (lam p. if geqi (length p) 2 then [(k, p)] else []) (allPaths t []))) trees)

let sprTargets = lam trees. lam ax.
  join (mapi (lam k. lam t.
    join (map (lam q.
      if null q then [] else
      let u = subAt t (initP q) in
      if gtf (getAge u) ax then [(k, q)] else [])
      (allPaths t []))) trees)

recursive let topoK = lam pm. lam sw. lam lt. lam dm. lam dmJ. lam nl. lam trees. lam ids.
  lam maxAge. lam psi. lam nEff. lam m. lam tailM. lam beta. lam keepKids. lam k.
  lam nAcc. lam nProp.
  if eqi k 0 then (trees, ids, psi, nAcc, nProp) else
  let useNNI = assume (Bernoulli 0.5) in
  let prop =
    if useNNI then
      let mvs = nniMoves trees in
      let nv = length mvs in
      if eqi nv 0 then None () else
      let u = assume (UniformDiscrete 0 (subi nv 1)) in
      match applyNNI trees (get mvs u) with (kk, t2) in
      let r2 = rebuildRoot pm sw lt keepKids t2 in
      let trees2 = set trees kk r2 in
      let nv2 = length (nniMoves trees2) in
      Some (trees2, ids, subf (nodeTotal lt r2) (nodeTotal lt (get trees kk)),
            subf (log (int2float nv)) (log (int2float nv2)))
    else
      let pr = prunable trees in
      let np = length pr in
      if eqi np 0 then None () else
      let u = assume (UniformDiscrete 0 (subi np 1)) in
      match get pr u with (k1, p) in
      let t1 = get trees k1 in
      let x = subAt t1 p in
      let pp = initP p in
      let y = subAt t1 (snoc pp (subi 1 (lastP p))) in
      let g = subAt t1 (initP pp) in
      let ax = getAge x in
      let lRev = subf (getAge g) (if gtf ax (getAge y) then ax else getAge y) in
      let t1p = replaceAt t1 pp y in
      let prunedF = set trees k1 t1p in
      let tg = sprTargets prunedF ax in
      let nt = length tg in
      let w = assume (UniformDiscrete 0 (subi nt 1)) in
      match get tg w with (k2, q) in
      let tt = get prunedF k2 in
      let uNode = subAt tt (initP q) in
      let v = subAt tt q in
      let lo = if gtf ax (getAge v) then ax else getAge v in
      let lFwd = subf (getAge uNode) lo in
      let na = assume (Uniform lo (getAge uNode)) in
      let qn = Node {age = na, msg = noMsg, left = v, right = x, lastWeight = 0.} in
      let tt2 = replaceAt tt q qn in
      let trees2a = set prunedF k2 tt2 in
      let rA = rebuildRoot pm sw lt keepKids (get trees2a k1) in
      let trees2b = set trees2a k1 rA in
      let rB = if eqi k1 k2 then rA else rebuildRoot pm sw lt keepKids (get trees2b k2) in
      let trees2 = set trees2b k2 rB in
      let ids2a = set ids k1 (getLeafIds rA) in
      let ids2 = set ids2a k2 (getLeafIds rB) in
      let oldTot = if eqi k1 k2 then nodeTotal lt t1
                   else addf (nodeTotal lt t1) (nodeTotal lt (get trees k2)) in
      let newTot = if eqi k1 k2 then nodeTotal lt rA else addf (nodeTotal lt rA) (nodeTotal lt rB) in
      let np2 = length (prunable trees2) in
      Some (trees2, ids2, subf newTot oldTot,
            addf (subf (log (int2float np)) (log (int2float np2))) (subf (log lFwd) (log lRev)))
  in
  match prop with Some (trees2, ids2, dLik, logH) then
    let psi2 = psiState pm sw lt dm dmJ nl trees2 ids2 maxAge nEff m tailM in
    let logA = addf dLik (addf (mulf beta (subf psi2 psi)) logH) in
    let a = assume (Uniform 0. 1.) in
    if ltf (log a) logA then
      topoK pm sw lt dm dmJ nl trees2 ids2 maxAge psi2 nEff m tailM beta keepKids (subi k 1)
            (addi nAcc 1) (addi nProp 1)
    else topoK pm sw lt dm dmJ nl trees ids maxAge psi nEff m tailM beta keepKids (subi k 1)
               nAcc (addi nProp 1)
  else topoK pm sw lt dm dmJ nl trees ids maxAge psi nEff m tailM beta keepKids (subi k 1) nAcc nProp
end

recursive
let clusterLookahead =
  lam pm. lam sw. lam lt. lam dm. lam nl. lam trees. lam ids. lam maxAge. lam seqLen. lam n.
  lam lookN. lam beta. lam m. lam cache. lam tailM. lam dmJ. lam moves. lam topo.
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
  let parent =
    if gti moves 0 then
      Node {age=age, msg=node_msg, left=stripKids leftChild, right=stripKids rightChild,
            lastWeight=node_total}
    else
      Node {age=age, msg=node_msg, left=stripMsg leftChild, right=stripMsg rightChild,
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
            else if eqi cache 1 then
              psiMemo pm sw lt dm dmJ nl trees ids new_ids maxAge age prevPsi n lo hi nEff m tailM wc
            else predictW pm sw lt dm dmJ nl new_trees new_ids age nEff m tailM 0. in
  let applied = addf incrW (mulf beta (subf psi prevPsi)) in
  fileWriteString wc (join ["[STEP] n=", int2string n,
               " raw=", float2string incrW,
               " psi=", float2string psi,
               " applied=", float2string applied, "\n"]);
  weight applied;
  resample;
  fileWriteString wc (join ["[POST] n=", int2string n,
               " raw=", float2string incrW, "\n"]);
  if and (or (gti moves 0) (gti topo 0)) (gti n 2) then
    match slideK pm sw lt dm dmJ nl new_trees new_ids age psi nEff m tailM beta moves
      with (tr2, mx2, psi2) in
    match topoK pm sw lt dm dmJ nl tr2 new_ids mx2 psi2 nEff m tailM beta (gti moves 0) topo 0 0
      with (tr3, ids3, psi3, nAcc, nProp) in
    (if gti topo 0 then
       fileWriteString wc (join ["[MOVE] n=", int2string n,
                    " acc=", int2string nAcc, "/", int2string nProp, "\n"])
     else ());
    clusterLookahead pm sw lt dm nl tr3 ids3 mx2 seqLen (subi n 1) lookN beta m cache
                     tailM dmJ moves topo wc psi3
  else
  clusterLookahead pm sw lt dm nl new_trees new_ids age seqLen (subi n 1) lookN beta m cache
                   tailM dmJ moves topo wc psi
end

let modelLookahead =
  lam trees. lam seqLength. lam q. lam dm. lam nl. lam lookN. lam beta.
  lam m. lam cache. lam tailM. lam ages. lam moves. lam topo. lam wc:WriteChannel. lam initWeight. lam lt:[Float].
  lam sw:ExtArr Float.
  -- Chosen once, outside the particle loop: this is in the model prefix that
  -- runs before the first assume, so every particle shares the closure.
  let pm = transitionFun q in
  let dmJ = if eqi ages 1 then map jcDist dm else [] in
  weight initWeight;
  clusterLookahead pm sw lt dm nl trees (map getLeafIds trees) 0.0 seqLength
                   (length trees) lookN beta m cache tailM dmJ moves topo wc 0.

