include "ext/mat-ext.mc"
type Tree
con Leaf : {age: Float, msg: Mat Float, id: Int} -> Tree
con Node : {age: Float, msg: Mat Float, left: Tree, right: Tree, lastWeight:Float} -> Tree
let getAge = lam n. match n with Node r then r.age else match n with Leaf r then r.age else never
let getMsg = lam n. match n with Leaf r then r.msg else match n with Node r then r.msg else never

-- Placeholder message for nodes that have been merged out of the forest and
-- whose partial likelihoods will never be read again. A single shared 0x4
-- bigarray, so a node that no longer needs its message costs a record instead
-- of seqLen*4 floats. matMakeUninit routes to externalExtArrMakeUninit and is
-- CFA-safe under `--cps partial` (unlike the stdlib `arrCreate`, whose empty
-- branch uses unsafeCoerce -- see arrCreateF below).
let noMsg : Mat Float = matMakeUninit extArrKindFloat64 0 4

-- Drop the message of a tree that is leaving the forest. Every `getMsg` in
-- the SMC models reads either a current forest root or a node just built from
-- current roots, so a merged-away subtree's message is dead. `lastWeight` is
-- carried through: coalescent.mc and coalescent-dist.mc read it back off
-- child nodes. Leaves are returned unchanged -- their messages are built once
-- by buildForest, outside `infer`, and shared by every particle, so
-- rebuilding one would allocate rather than save.
let stripMsg = lam t.
  match t with Node r then
    Node {age = r.age, msg = noMsg, left = r.left, right = r.right,
          lastWeight = r.lastWeight}
  else t

-- Keep partial-likelihood messages within `d` levels of `t` and strip deeper.
-- `stripMsg` alone leaves only the newest node reachable, which is enough for
-- the sequential merges but not for a topology move: a narrow exchange at a
-- forest root needs the messages of the root's children AND grandchildren.
-- Applying `keepDepth 2` to each child when a parent is built slides a
-- two-level retention window up the tree as it grows, so the live-message count
-- stays bounded (~7 per root) instead of growing with tree depth.
-- Leaves are returned unchanged, exactly as stripMsg does.
recursive let keepDepth = lam d. lam t.
  match t with Node r then
    if lti d 1 then stripMsg t
    else Node {r with left  = keepDepth (subi d 1) r.left,
                      right = keepDepth (subi d 1) r.right}
  else t
end

-- Does this node still carry a real message? `noMsg` is the shared 0 x 4
-- placeholder, so a stripped node has m = 0. A topology move must check this
-- before using a subtree: the retention window is finite, and after a move the
-- rearranged nodes sit at different depths than they did when it was applied.
let hasMsg = lam t. gti (getMsg t).m 0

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
let collectSplits = lam tree.
  match tree with Leaf l then
    ([l.id], [])                  -- (leaf set, splits)
  else match tree with Node n then
    match collectSplits n.left with (leftLeaves, leftSplits) in
    match collectSplits n.right with (rightLeaves, rightSplits) in
    let thisLeaves = join [leftLeaves, rightLeaves] in
    let allSplits  = join [leftSplits, rightSplits, [thisLeaves]] in
    (thisLeaves, allSplits)
  else error "unexpected"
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

	
let printIntList = lam xs:[Int].
  join ["[", strJoin "," (map int2string xs), "]"]

let splitPrint =  lam treeSamples. lam weights. foldl2 (lam acc. lam tree. lam w. 
	match collectSplits (get tree 0) with (_, splits) in
	let splits:[[Int]] = splits in
	let splits = join ["[", strJoin "," (map (lam split. printIntList split) splits),"]"] in
	join [acc, splits," ", float2string w, "\n"]
) "" treeSamples weights


let triGet = lam dTri:[[Float]]. lam i:Int. lam j:Int.
  -- assumes i > j
  get (get dTri (subi i 1)) j

let idx2 = lam n:Int. lam i:Int. lam j:Int.
  addi (muli i n) j

-- CFA-safe Float array creator. The stdlib polymorphic `arrCreate` uses
-- `unsafeCoerce` in its empty-array branch, which the alignment CFA pass run by
-- `--cps partial` cannot analyze ("Constant not supported in CFA: unsafeCoerce").
-- This builds the array via `arrMakeUninitFloat`, which is CFA-safe (the leaf
-- message construction already relies on it under `--cps partial`).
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


-- Log-likelihood of a node message, marginalising over root states with a flat
-- stationary distribution. Was duplicated verbatim in seven model files, along
-- with the `sumLog` recursion it used; the recursion is now a single external
-- (extArrSumLogFloat64), which avoids a per-site FFI call and boxed float.
let total_loglikes = lam nodeMsg:Mat Float.
  let s = nodeMsg.n in
  let vec = matMake extArrKindFloat64 s 1 0.25 in
  let col = matMulExn nodeMsg vec in
  -- col is m x 1 row-major, so element (i,0) is at index i in col.arr
  extArrSumLogFloat64 col.arr col.m

-- As total_loglikes, but the root marginal is flat only once the forest has
-- collapsed to a single tree (n <= 2). Used by the "last-weight" telescoping
-- models. Was duplicated in coalescent.mc and coalescent-dist.mc.
let totalw = lam nodeMsg:Mat Float. lam n:Int.
  let s = nodeMsg.n in
  let w = if gti n 2 then 1.0 else divf 1.0 (int2float s) in
  let vec = matMake extArrKindFloat64 s 1 w in
  let col = matMulExn nodeMsg vec in
  extArrSumLogFloat64 col.arr col.m

-- As total_loglikes, but each site contributes with the multiplicity `sw` gives
-- it. Site-compressed alignments keep one column per distinct pattern, so every
-- per-site quantity has to be weighted by how many real columns that pattern
-- stands for. `sw` is all ones for an uncompressed alignment, and `1.0 *. x` is
-- exact in IEEE, so this is bit-identical to total_loglikes there (same
-- left-to-right summation order as extArrSumLogFloat64).
-- Called once per leaf at startup, never inside `infer`.
let total_loglikes_w = lam nodeMsg:Mat Float. lam sw:[Float].
  let s = nodeMsg.n in
  let vec = matMake extArrKindFloat64 s 1 0.25 in
  let col = matMulExn nodeMsg vec in
  foldli (lam acc. lam i. lam w.
      addf acc (mulf w (log (extArrGetExn col.arr i))))
    0. sw


-- JC69 transition matrix P(t) = exp(Q*t) in closed form, for the Jukes-Cantor
-- rate matrix Q (diagonal -1, off-diagonal 1/3) that every model here uses:
--   P_ii = 1/4 + 3/4 e^(-4t/3)      P_ij = 1/4 - 1/4 e^(-4t/3)
-- Owl's expm does scaling-and-squaring with a Pade approximant, allocating
-- several 4x4 intermediates per call, and it runs twice per merge. This is one
-- `exp` and a 16-element fill. It also keeps Owl out of the merge hot path,
-- which matters once particles run on separate domains -- Owl's scratch and
-- PRNG state is process-global.
let jcTransitionMat : Float -> Mat Float = lam t.
  let e = exp (negf (mulf (divf 4. 3.) t)) in
  let d = addf 0.25 (mulf 0.75 e) in
  let o = subf 0.25 (mulf 0.25 e) in
  matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64
    [d, o, o, o,  o, d, o, o,  o, o, d, o,  o, o, o, d])

-- Is `q` exactly the 4x4 Jukes-Cantor rate matrix? The drivers write the
-- entries as literal `negf 1.` / `divf 1. 3.`, so exact equality is the right
-- test -- an approximate one would silently accept a rate matrix this closed
-- form does not describe.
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

-- Transition-matrix function for a rate matrix: the JC69 closed form when `q`
-- is the Jukes-Cantor matrix, the general expm otherwise. Chosen once at
-- startup, so a gtr/ model that includes this file keeps working unchanged.
let transitionFun : Mat Float -> (Float -> Mat Float) = lam q.
  if isJcRateMat q then jcTransitionMat
  else lam t. matExpExn (matScale t q)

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
  () with () in


-- keepDepth must retain exactly the window a narrow exchange needs and no more,
-- and hasMsg must agree with it. Built as a 3-level tree so the boundary is
-- visible: root -> children -> grandchildren -> great-grandchildren.
utest
  let m = lam. matMake extArrKindFloat64 2 4 1.0 in
  let lf = lam i. Leaf {age = 0.0, msg = m (), id = i} in
  let nd = lam a. lam l. lam r. Node {age = a, msg = m (), left = l, right = r,
                                      lastWeight = 0.0} in
  --        root
  --      /      \
  --    g1        g2          (children)
  --   /  \      /  \
  --  a    b    c    d        (grandchildren)
  let g1 = nd 1.0 (lf 0) (lf 1) in
  let g2 = nd 2.0 (lf 2) (lf 3) in
  let top = nd 3.0 g1 g2 in
  let kids = lam t. match t with Node r then (r.left, r.right) else never in

  utest hasMsg top with true in
  utest hasMsg (stripMsg top) with false in
  utest hasMsg (lf 0) with true in
  -- leaves are never stripped, at any depth
  utest hasMsg (stripMsg (lf 0)) with true in

  -- keepDepth 2: root and children keep messages, grandchildren do not
  let k2 = keepDepth 2 top in
  utest hasMsg k2 with true in
  match kids k2 with (c1, c2) in
  utest hasMsg c1 with true in
  utest hasMsg c2 with true in
  match kids c1 with (gc1, gc2) in
  utest hasMsg gc1 with true in   -- these are Leaves, kept by definition
  utest hasMsg gc2 with true in

  -- The boundary, checked the way the model actually uses it: when a parent is
  -- built it applies `keepDepth 2` to each CHILD, so from the parent's view
  -- depth 1 and depth 2 keep messages and depth 3 does not. That is exactly the
  -- window a narrow exchange needs (root's children and grandchildren).
  -- Needs four internal levels to see it: h3 -> h2 -> h1 -> leaves.
  let h1 = nd 1.0 (lf 5) (lf 6) in
  let h2 = nd 2.0 h1 (lf 7) in
  let h3 = nd 3.0 h2 (lf 8) in
  let kept = keepDepth 2 h3 in          -- as applied to a child when building a parent
  utest hasMsg kept with true in        -- depth 1 from the parent
  match kids kept with (l2, _) in
  utest hasMsg l2 with true in          -- h2, depth 2 -- still kept
  match kids l2 with (l3, _) in
  utest hasMsg l3 with false in         -- h1, depth 3 -- stripped
  match kids l3 with (l4, _) in
  utest hasMsg l4 with true in          -- a Leaf below it, never stripped

  -- keepDepth 0 strips the node itself
  utest hasMsg (keepDepth 0 top) with false in
  -- and keepDepth never touches ages or structure
  utest getAge k2 with 3.0 in
  () with () in ()
