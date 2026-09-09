-- Score ONE given tree (topology + node ages) under the lookahead weighting.
--
-- The merge order is FORCED and the node ages are FIXED, both supplied at run
-- time, and K = 1. Under those conditions the model has no randomness on the
-- main path, so the reported norm constant is literally
--     initWeight + sum_k applied_k
-- and, because initWeight = n*L*log 0.25 cancels the leaves' total_loglikes,
-- the incrW terms telescope to
--     total_loglikes(root) = sum_sites log( sum_x 0.25 * L_root(x) ),
-- which is the JC69 Felsenstein likelihood -- MrBayes's `LnL` column for the
-- same tree under `lset nst=1 rates=equal` + `statefreqpr=fixed(equal)`.
--
-- So one number tests two things at once:
--   * the model scores a tree the way an independent implementation does, and
--   * the lookahead correction  applied_k = incrW_k + beta*(psi_k - psi_{k-1})
--     telescopes exactly, since any leftover psi would move the total off LnL.
-- Feed it trees from a MrBayes .t file with their LnL from the matching .p.
--
-- stdin format:  K:lookN:beta:sel:m:form:order:ages:steps:tl:sp
--   sel, m   predictor, exactly as in coalescent-original-lookahead-dist-toy4.mc:
--            sel=0 with m=0 full sweep, m>0 m random pairs, m<0 state-hash;
--            sel=1 distance-guided (the m closest pairs get scored).
--   form     0 = the shipped incremental form, incrW + beta*(psi - prevPsi).
--            1 = DELIBERATELY BROKEN control, incrW + beta*psi: the credit is
--                never debited, so the total misses LnL by beta*sum(psi). It
--                exists so the check can be shown to have power -- a test that
--                cannot fail proves nothing.
--   order    merges in event order, `|`-separated; each merge `left,right`
--            with `+`-joined leaf ids per side, e.g. `0,1|2,3|0+1,2+3`.
--   ages     `,`-separated node ages, same event order as `order`.
--
-- Taxa ids: 0=Tarsius 1=Lemur 2=Homo 3=Pan 4=Gorilla 5=Pongo 6=Hylobates
--           7=M_fuscata 8=M_mulatta 9=M_fascicularis 10=M_sylvanus 11=Saimiri
include "../../data/primates_pruned.mc"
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
let clusterScore =
  lam q. lam dm. lam nl. lam trees. lam n.
  lam lookN. lam beta. lam sel. lam m. lam form.
  lam mergeOrder. lam ages. lam wc:WriteChannel. lam prevPsi.
  if eqi n 1 then trees else
  match mergeOrder with [(leftIds, rightIds)] ++ restOrder in
  match ages with [age] ++ restAges in
  -- Forced: the pair is looked up by leaf id instead of drawn, and `age` is
  -- the supplied node age instead of maxAge + Exponential(10).
  let ia = findTreeByLeafIds trees leftIds in
  let ib = findTreeByLeafIds trees rightIds in
  let lo = mini ia ib in
  let hi = maxi ia ib in
  let leftChild  = get trees lo in
  let rightChild = get trees hi in
  match mergeEval q leftChild rightChild age with (node_msg, incrW) in
  -- The children leave the forest here for good; `stripMsg` drops their
  -- partial-likelihood matrices. NOTE: the rollout parent inside predictW is
  -- deliberately NOT stripped -- its children are live forest roots that stay
  -- reachable through `trees` regardless, so stripping there would allocate a
  -- node per candidate and save nothing.
  let parent = Node {age=age, msg=node_msg, left=stripMsg leftChild, right=stripMsg rightChild,
                     lastWeight=0.0} in
  let new_trees = join ([slice trees 0 lo, slice trees (addi lo 1) hi,
                         slice trees (addi hi 1) n, [parent]]) in
  let nEff = mini lookN (subi n 2) in
  let psi = if lti nEff 1 then 0.
            else predictW q dm nl new_trees age nEff sel m 0. in
  let applied = if eqi form 0 then addf incrW (mulf beta (subf psi prevPsi))
                else addf incrW (mulf beta psi) in
  fileWriteString wc (join ["[STEP] n=", int2string n,
               " raw=", float2string incrW,
               " psi=", float2string psi,
               " applied=", float2string applied, "\n"]);
  weight applied;
  resample;
  clusterScore q dm nl new_trees (subi n 1) lookN beta sel m form
               restOrder restAges wc psi
end

let modelScore =
  lam trees. lam q. lam dm. lam nl. lam lookN. lam beta. lam sel. lam m.
  lam form. lam mergeOrder. lam ages. lam wc:WriteChannel. lam initWeight.
  weight initWeight;
  clusterScore q dm nl trees (length trees) lookN beta sel m form
               mergeOrder ages wc 0.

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
match strSplit ":" info with
  [p, lookNs, betas, sels, ms, forms, orders, agesStr,
   filenameSteps, filenameTl, filenameSp] in
let lookN = floorfi (string2float lookNs) in
let beta = string2float betas in
let sel = floorfi (string2float sels) in
let m = floorfi (string2float ms) in
let form = floorfi (string2float forms) in

-- `0,1|2,3|0+1,2+3` -> [([0],[1]), ([2],[3]), ([0,1],[2,3])]
let parseIds = lam s. map (lam x. floorfi (string2float x)) (strSplit "+" s) in
let mergeOrder:[([Int],[Int])] = map
  (lam mstr. match strSplit "," mstr with [l, r] in (parseIds l, parseIds r))
  (strSplit "|" orders) in
let ages:[Float] = map string2float (strSplit "," agesStr) in

match fileWriteOpen filenameSteps with Some wc in
let model = (lam. modelScore trees q dm nl lookN beta sel m form
                             mergeOrder ages wc initWeight) in
let dist = infer (BPF {particles = floorfi (string2float p), cps="partial"}) model in
fileWriteFlush wc;
fileWriteClose wc;

postProcessTree dist filenameTl filenameSp true
