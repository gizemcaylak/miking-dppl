include "matrix.mc"
include "ext/mat-ext.mc"
include "ext/dist-ext.mc"
include "../../helper/helper.mc"
include "../../helper/buildTree.mc"
include "ext/file-ext.mc"

let slice = lam seq. lam beg. lam mend.
    subsequence seq beg (subi mend beg)

let matrixGet = lam row. lam col. lam mtx.
  matGetExn mtx row col

let pickpair = lam n.
  let i = assume (UniformDiscrete 0 (subi n 1)) in
  let j = assume (UniformDiscrete 0 (subi n 2)) in
  if lti j i then (i,j) else (i,addi j 1)

let iid = lam f. lam p. lam n.
  let params = make n p in
  map f params

let applyPRows = lam p:Mat Float. lam m:Mat Float.
  matMulExn m (matTranspose p)



recursive let getLeafIds = lam tree.
  match tree with Leaf l then [l.id]
  else match tree with Node nd then
    join [getLeafIds nd.left, getLeafIds nd.right]
  else []
end

let findTreeByLeafIds = lam trees. lam targetIds.
  let targetSorted = sort subi targetIds in
  recursive let helper = lam idx.
    if eqi idx (length trees) then error "findTreeByLeafIds: target not found"
    else
      let treeIdsSorted = sort subi (getLeafIds (get trees idx)) in
      if eqSeq eqi treeIdsSorted targetSorted then idx
      else helper (addi idx 1)
  in helper 0

recursive
let clusterForced = lam q. lam trees. lam maxAge. lam seqLen. lam mergeOrder. lam wc:WriteChannel.
  if eqi (length trees) 1 then trees else
  match mergeOrder with [] then error "clusterForced: mergeOrder exhausted before tree is complete"
  else
  match mergeOrder with [(leftIds, rightIds)] ++ rest in
  let ia = findTreeByLeafIds trees leftIds in
  let ib = findTreeByLeafIds trees rightIds in
  let n = length trees in
  let pairs = if lti ia ib then (ia, ib) else (ib, ia) in
  let leftChild  = get trees pairs.0 in
  let rightChild = get trees pairs.1 in
  let children = [leftChild, rightChild] in
  let t = assume (Exponential 10.0) in
  let age = addf t maxAge in
  let ps = map (lam c. matTranspose (matExpExn (matScale (subf age (getAge c)) q))) children in
  let leftPost  = applyPRows (get ps 0) (getMsg leftChild) in
  let rightPost = applyPRows (get ps 1) (getMsg rightChild) in
  let node_msg = matElemMulExn leftPost rightPost in
  let lw_left  = total_loglikes (getMsg leftChild) in
  let lw_right = total_loglikes (getMsg rightChild) in
  let lw_node  = total_loglikes node_msg in
  let incrW = subf lw_node (addf lw_left lw_right) in
  let leftIdStr  = strJoin "," (map int2string (getLeafIds leftChild)) in
  let rightIdStr = strJoin "," (map int2string (getLeafIds rightChild)) in
  fileWriteString wc (join ["[STEP] n=", int2string n,
               " left=[", leftIdStr, "] right=[", rightIdStr, "]",
               " logw=", float2string lw_node,
               " incr=", float2string incrW, "\n"]);
  -- Build the new forest BEFORE the resample checkpoint. Under `cps=partial`
  -- the continuation captures only the variables still free after `resample`,
  -- so doing this first lets `trees` and both children die here rather than
  -- survive the checkpoint. `stripMsg` drops each child's partial-likelihood
  -- matrix as it leaves the forest: from here on only forest roots are ever
  -- read for their messages.
  let parent = Node {age=age, msg = node_msg, left = stripMsg leftChild, right = stripMsg rightChild, lastWeight=0.0} in
  let lo = mini pairs.0 pairs.1 in
  let hi = maxi pairs.0 pairs.1 in
  let new_trees = join ([slice trees 0 lo, slice trees (addi lo 1) hi, slice trees (addi hi 1) n, [parent]]) in
  weight (negf lw_left);
  weight (negf lw_right);
  weight lw_node;
  resample;
  -- Emitted AFTER resample: one line per SURVIVING particle, carrying the incr it
  -- was selected on. Comparing [POST] against [STEP] shows what resampling kept.
  -- incrW is still in scope here, so this needs no extra state.
  fileWriteString wc (join ["[POST] n=", int2string n,
               " incr=", float2string incrW, "\n"]);
  clusterForced q new_trees age seqLen rest wc
end

let modelForced = lam trees. lam seqLength. lam q. lam mergeOrder. lam wc:WriteChannel. lam initWeight.
  weight initWeight;
  clusterForced q trees 0.0 seqLength mergeOrder wc
