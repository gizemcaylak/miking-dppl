include "matrix.mc"
include "ext/mat-ext.mc"
include "ext/dist-ext.mc"
include "../../helper/helper.mc"
include "../../helper/buildTree.mc"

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




recursive
let cluster = lam q. lam trees. lam maxAge. lam seqLen. lam n.
  if eqi n 1 then trees else
  let pairs = pickpair n in
  let leftChild = get trees pairs.0 in
  let rightChild = get trees pairs.1 in
  let children = [leftChild, rightChild] in
  let t = assume (Exponential 10.0) in
  let age = addf t maxAge in
  let ps = map (lam c. matTranspose (matExpExn (matScale (subf age (getAge c)) q))) children in
  iter (lam c. match c with Node n then weight (negf n.lastWeight) else ()) children;
  let leftPost  = matMulExn (getMsg leftChild)(get ps 0) in -- if q is not symmetric, (matTranspose (get ps 0))
  let rightPost = matMulExn (getMsg rightChild) (get ps 1) in   
  let node_msg = matElemMulExn leftPost rightPost in  
  let lastW = totalw node_msg n in
  -- Build the new forest BEFORE the resample checkpoint. Under `cps=partial`
  -- the continuation captures only the variables still free after `resample`,
  -- so doing this first lets `trees` and both children die here rather than
  -- survive the checkpoint. `stripMsg` drops each child's partial-likelihood
  -- matrix as it leaves the forest: from here on only forest roots are ever
  -- read for their messages.
  let parent = Node {age=age, msg = node_msg,left = stripMsg leftChild, right = stripMsg rightChild, lastWeight=lastW} in
  let min = mini pairs.0 pairs.1 in
  let max = maxi pairs.0 pairs.1 in
  let new_trees = join ([slice trees 0 min, slice trees (addi min 1) max, slice trees (addi max 1) n, [parent]]) in
  weight lastW;
  resample;
  cluster q new_trees age seqLen (subi n 1)
end

let model = lam trees. lam seqLength. lam q.
  cluster q trees 0.0 seqLength (length trees)
