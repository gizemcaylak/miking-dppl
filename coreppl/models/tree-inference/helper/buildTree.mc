include "ext/math-ext.mc"
include "string.mc"
include "seq.mc"
include "ext/arr-ext.mc"
include "ext/mat-ext.mc"
type Tree
con Leaf : {age: Float, msg: Mat Float, id: Int} -> Tree
con Node : {age: Float, msg: Mat Float, left: Tree, right: Tree, lastWeight:Float} -> Tree
let getAge = lam n. match n with Node r then r.age else match n with Leaf r then r.age else never
let getMsg = lam n. match n with Leaf r then r.msg else match n with Node r then r.msg else never

-- Shared empty message for nodes whose partial likelihoods are no longer needed.
let noMsg : Mat Float = matMakeUninit extArrKindFloat64 0 4

-- Drop the message of a subtree that leaves the forest (leaves keep theirs:
-- they are shared by all particles).
let stripMsg = lam t.
  match t with Node r then
    Node {age = r.age, msg = noMsg, left = r.left, right = r.right,
          lastWeight = r.lastWeight}
  else t

recursive let getLeafIds = lam tree.
  match tree with Leaf l then [l.id]
  else match tree with Node nd then
    join [getLeafIds nd.left, getLeafIds nd.right]
  else []
end

let getLeafMessage = lam seq:Int.
  if eqi seq 0 then (1.0, 0.0, 0.0, 0.0)
  else if eqi seq 1 then (0.0, 1.0, 0.0, 0.0)
  else if eqi seq 2 then (0.0, 0.0, 1.0, 0.0)
  else if eqi seq 3 then (0.0, 0.0, 0.0, 1.0)
  else if eqi seq 4 then (1.0, 1.0, 1.0, 1.0)
  else error "Invalid state at leaf"

-- implement of Array
let leafMsgMat = lam seqLen:Int. lam xs:[Int].
  let a = arrMakeUninitFloat (muli seqLen 4) in
  recursive let fill = lam i:Int. lam ys:[Int].
    switch ys
    case [] then ()
    case [y] ++ ys then
      let v = getLeafMessage y in
      let base = muli i 4 in
      arrSetExn a (base)        v.0;
      arrSetExn a (addi base 1) v.1;
      arrSetExn a (addi base 2) v.2;
      arrSetExn a (addi base 3) v.3;
      fill (addi i 1) ys
    end
  in
    fill 0 xs;
    matFromArrExn seqLen 4 (extArrOfArr extArrKindFloat64 a)
recursive
let buildForest = lam data. lam forest:[Tree]. lam index. lam data_len. lam seq_len.
  foldl (lam forest. lam seq.
    let newMessage = leafMsgMat seq_len seq in
    let newLeaf = Leaf {age=0.0, msg=newMessage, id=length forest} in
    let newForest = join ([forest,[newLeaf]]) in
    newForest
  ) [] data
end
recursive
let branchLengths = lam tree. lam tl.
	let age = getAge tree in
	match tree with Node n then
		let t = subf age (getAge n.left) in
		let tl = branchLengths n.left (cons t tl) in
		let t = subf age (getAge n.right) in
		branchLengths n.right (cons t tl)
	else tl
end
let branchLengthRes = lam treeSamples. lam weights. foldl2 (lam acc. lam tree. lam w. 
	let branchLens:[Float] = branchLengths (get tree 0) [] in
	let branchLens = join ["[ ", strJoin ", " (map float2string branchLens), " ]"] in
	join [acc, branchLens," ", float2string w, "\n"]
) "" treeSamples weights


let triGet = lam dTri:[[Float]]. lam i:Int. lam j:Int.
  -- assumes i > j
  get (get dTri (subi i 1)) j

let idx2 = lam n:Int. lam i:Int. lam j:Int.
  addi (muli i n) j

-- Float array creator that the CFA pass of `--cps partial` accepts (the stdlib
-- `arrCreate` does not).
let arrCreateF : Int -> (Int -> Float) -> Arr Float = lam n. lam f.
  let a = arrMakeUninitFloat n in
  recursive let work = lam i.
    if eqi i n then () else (arrSetExn a i (f i); work (addi i 1))
  in
  work 0;
  a

let triToFlatSymArr = lam dTri:[[Float]].
  let n = addi (length dTri) 1 in
	arrCreateF (muli n n) (lam k.
	  let i = divi k n in
	  let j = modi k n in
	  if eqi i j then 0.0
	  else if gti i j then triGet dTri i j
	  else triGet dTri j i
	)


-- Log-likelihood of a node message under a flat root distribution.
let total_loglikes = lam nodeMsg:Mat Float.
  let s = nodeMsg.n in
  let vec = matMake extArrKindFloat64 s 1 0.25 in
  let col = matMulExn nodeMsg vec in
  -- col is m x 1 row-major, so element (i,0) is at index i in col.arr
  extArrSumLogFloat64 col.arr

-- As total_loglikes, but with a flat root marginal only once n <= 2.
let totalw = lam nodeMsg:Mat Float. lam n:Int.
  let s = nodeMsg.n in
  let w = if gti n 2 then 1.0 else divf 1.0 (int2float s) in
  let vec = matMake extArrKindFloat64 s 1 w in
  let col = matMulExn nodeMsg vec in
  extArrSumLogFloat64 col.arr

-- As total_loglikes, with each site weighted by `sw` (pattern counts for a
-- site-compressed alignment, otherwise all ones).
let total_loglikes_w = lam nodeMsg:Mat Float. lam sw:[Float].
  let s = nodeMsg.n in
  let vec = matMake extArrKindFloat64 s 1 0.25 in
  let col = matMulExn nodeMsg vec in
  foldli (lam acc. lam i. lam w.
      addf acc (mulf w (log (extArrGetExn col.arr i))))
    0. sw


-- JC69 transition matrix P(t) = exp(Qt) in closed form:
--   P_ii = 1/4 + 3/4 e^(-4t/3)      P_ij = 1/4 - 1/4 e^(-4t/3)
let jcTransitionMat : Float -> Mat Float = lam t.
  let e = exp (negf (mulf (divf 4. 3.) t)) in
  let d = addf 0.25 (mulf 0.75 e) in
  let o = subf 0.25 (mulf 0.25 e) in
  matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64
    [d, o, o, o,  o, d, o, o,  o, o, d, o,  o, o, o, d])

-- Is `q` exactly the Jukes-Cantor rate matrix (diagonal -1, off-diagonal 1/3)?
let isJcRateMat : Mat Float -> Bool = lam q.
  if eqi q.m 4 then if eqi q.n 4 then
    let third = divf 1. 3. in
    foldl (lam acc. lam i.
      foldl (lam acc. lam j.
        if acc then
          eqf (matGetExn q i j) (if eqi i j then negf 1. else third)
        else false)
        acc [0, 1, 2, 3])
      true [0, 1, 2, 3]
  else false else false

-- Transition-matrix function for `q`: the JC69 closed form when it applies,
-- the matrix exponential otherwise. Built once, outside the particle loop.
let transitionFun : Mat Float -> (Float -> Mat Float) = lam q.
  if isJcRateMat q then jcTransitionMat
  else lam t. matExpExn (matScale t q)

-- Merge roots a and b at `age`. pm is the transition-matrix function, sw the
-- site weights, ta/tb the children's log-likelihoods (nodeTotal). Returns
-- (node message, log-likelihood gain, node log-likelihood).
let mergeEval = lam pm. lam sw. lam a. lam b. lam age. lam ta. lam tb.
  let ea = pm (subf age (getAge a)) in
  let eb = pm (subf age (getAge b)) in
  match matMsgMergeLogLike (getMsg a) (getMsg b) ea eb sw with (tm, msg) in
  let s = subf tm (addf ta tb) in
  (msg, s, tm)

-- Log-likelihood of a forest root: stored in `lastWeight` for internal nodes,
-- looked up in the leaf table `lt` for leaves.
let nodeTotal = lam lt:[Float]. lam t.
  match t with Node r then r.lastWeight
  else match t with Leaf l then get lt l.id
  else never

mexpr

let dGet = lam d:Arr Float. lam n:Int. lam i:Int. lam j:Int. arrGetExn d (idx2 n i j) in
-- helper: index in flattened n×n
let idx2 = lam n:Int. lam i:Int. lam j:Int. addi (muli i n) j in


------------------------------------------------------------
-- UTESTS
------------------------------------------------------------

utest
  -- Example triangular matrix for n=4
  -- Full symmetric should be:
  -- 0  5  3  5
  -- 5  0  6  2
  -- 3  6  0  7
  -- 5  2  7  0
  let dTri = [
    [5.0],           -- (1,0)
    [3.0, 6.0],      -- (2,0), (2,1)
    [5.0, 2.0, 7.0]  -- (3,0), (3,1), (3,2)
  ] in
  let a = triToFlatSymArr dTri in
  let n = 4 in

  -- length is n*n
  utest arrLength a with (muli n n) in

  -- diagonal zeros
  utest dGet a n 0 0 with 0.0 in
  utest dGet a n 1 1 with 0.0 in
  utest dGet a n 2 2 with 0.0 in
  utest dGet a n 3 3 with 0.0 in

  -- spot-check upper triangle values
  utest dGet a n 0 1 with 5.0 in
  utest dGet a n 0 2 with 3.0 in
  utest dGet a n 0 3 with 5.0 in
  utest dGet a n 1 2 with 6.0 in
  utest dGet a n 1 3 with 2.0 in
  utest dGet a n 2 3 with 7.0 in

  -- symmetry checks (lower triangle mirrors)
  utest dGet a n 1 0 with 5.0 in
  utest dGet a n 2 0 with 3.0 in
  utest dGet a n 3 0 with 5.0 in
  utest dGet a n 2 1 with 6.0 in
  utest dGet a n 3 1 with 2.0 in
  utest dGet a n 3 2 with 7.0 in
  () with () in

utest
  -- Edge case: n = 2 (one distance)
  -- Full:
  -- 0 9
  -- 9 0
  let dTri = [[9.0]] in
  let a = triToFlatSymArr dTri in
  let n = 2 in
  utest arrLength a with 4 in
  utest dGet a n 0 0 with 0.0 in
  utest dGet a n 1 1 with 0.0 in
  utest dGet a n 0 1 with 9.0 in
  utest dGet a n 1 0 with 9.0 in
  () with () in

utest
  -- Another sanity case: n = 3
  -- tri:
  -- (1,0)=1
  -- (2,0)=2, (2,1)=4
  -- Full:
  -- 0 1 2
  -- 1 0 4
  -- 2 4 0
  let dTri = [
    [1.0],
    [2.0, 4.0]
  ] in
  let a = triToFlatSymArr dTri in
  let n = 3 in
  utest dGet a n 0 1 with 1.0 in
  utest dGet a n 1 0 with 1.0 in
  utest dGet a n 0 2 with 2.0 in
  utest dGet a n 2 0 with 2.0 in
  utest dGet a n 1 2 with 4.0 in
  utest dGet a n 2 1 with 4.0 in
  utest dGet a n 0 0 with 0.0 in
  utest dGet a n 1 1 with 0.0 in
  utest dGet a n 2 2 with 0.0 in
  () with () in

-- total_loglikes_w: the weighted form must be exactly the unweighted one when
-- every site stands for itself, and must equal the unweighted value on the
-- expanded alignment when it does not. This is the whole correctness claim of
-- site-pattern compression, so it is checked on both sides.
utest
  -- Three sites: a resolved A, a resolved C repeated three times, and a fully
  -- ambiguous column. Row-major L x 4.
  let msgOf = lam rows.
    matFromArrExn (length rows) 4
      (extArrOfSeq extArrKindFloat64 (join rows)) in
  let sA = [1., 0., 0., 0.] in
  let sC = [0., 1., 0., 0.] in
  let sN = [1., 1., 1., 1.] in

  let compressed = msgOf [sA, sC, sN] in
  let expanded   = msgOf [sA, sC, sC, sC, sN] in

  -- all-ones weights are inert
  utest total_loglikes_w compressed [1., 1., 1.] with total_loglikes compressed in
  utest total_loglikes_w expanded [1., 1., 1., 1., 1.] with total_loglikes expanded in

  -- and the multiplicity reproduces the expanded alignment
  utest total_loglikes_w compressed [1., 3., 1.] with total_loglikes expanded in

  -- values: log 0.25 per resolved site, log 1.0 = 0 for the ambiguous one
  utest total_loglikes_w compressed [1., 3., 1.]
    with addf (log 0.25) (mulf 3. (log 0.25)) in
  utest total_loglikes_w compressed [0., 0., 0.] with 0. in
  () with () in


-- jcTransitionMat must agree with the general expm path it replaces. Compared
-- against Owl at a spread of branch lengths, including the t=0 identity and a
-- long branch where P approaches the 1/4 stationary matrix.
utest
  let q = matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64
    [negf 1., divf 1. 3., divf 1. 3., divf 1. 3.,
     divf 1. 3., negf 1., divf 1. 3., divf 1. 3.,
     divf 1. 3., divf 1. 3., negf 1., divf 1. 3.,
     divf 1. 3., divf 1. 3., divf 1. 3., negf 1.]) in

  utest isJcRateMat q with true in
  -- a rate matrix that is NOT JC must fall back, or the closed form is wrong
  utest isJcRateMat (matMake extArrKindFloat64 4 4 0.5) with false in
  utest isJcRateMat (matMake extArrKindFloat64 3 3 0.5) with false in

  let maxAbsDiff = lam a. lam b.
    foldl (lam acc. lam i.
      let d = absf (subf (extArrGetExn a.arr i) (extArrGetExn b.arr i)) in
      if gtf d acc then d else acc) 0. (create 16 (lam i. i)) in

  let closeEnough = lam t.
    let d = maxAbsDiff (jcTransitionMat t) (matExpExn (matScale t q)) in
    ltf d 1e-14 in

  utest closeEnough 0.0 with true in
  utest closeEnough 0.001 with true in
  utest closeEnough 0.01 with true in
  utest closeEnough 0.1 with true in
  utest closeEnough 0.5 with true in
  utest closeEnough 1.0 with true in
  utest closeEnough 5.0 with true in

  -- t = 0 is exactly the identity
  let p0 = jcTransitionMat 0.0 in
  utest matGetExn p0 0 0 with 1.0 in
  utest matGetExn p0 0 1 with 0.0 in

  -- every row is a probability distribution
  let rowSum = lam p. lam i.
    foldl (lam acc. lam j. addf acc (matGetExn p i j)) 0. [0, 1, 2, 3] in
  -- (to within rounding: d + 3o is 1 exactly in real arithmetic, not in IEEE)
  let sumsToOne = lam t. lam i. ltf (absf (subf (rowSum (jcTransitionMat t) i) 1.0)) 1e-15 in
  utest sumsToOne 0.3 0 with true in
  utest sumsToOne 2.0 2 with true in

  -- transitionFun picks the closed form for JC and expm otherwise
  utest maxAbsDiff (transitionFun q 0.7) (jcTransitionMat 0.7) with 0.0 in
  () with () in ()
