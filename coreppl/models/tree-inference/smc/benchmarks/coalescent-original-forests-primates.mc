-- Unconstrained SMC on primates with per-particle forest-partition tracking.
-- Writes [STEP] lines (incremental log-weight) and [PART] lines (forest
-- partition string) at the start of each merge step.
--
-- stdin format:  K:steps_forests:tl:sp
-- Species IDs: 0=Tarsius 1=Lemur 2=Homo 3=Pan 4=Gorilla 5=Pongo
--              6=Hylobates 7=M.fus 8=M.mul 9=M.fas 10=M.syl 11=Saimiri

include "../../data/primates_pruned.mc"
include "../models/coalescent-original-forced.mc"
include "../../helper/buildTree.mc"
include "../../helper/postProcess.mc"

-- Random pair picker
let pickpair = lam n.
  let i = assume (UniformDiscrete 0 (subi n 1)) in
  let j = assume (UniformDiscrete 0 (subi n 2)) in
  if lti j i then (i,j) else (i,addi j 1)

-- Collect all leaf IDs in a subtree
recursive
let getLeafIds = lam tree.
  match tree with Leaf l then [l.id]
  else match tree with Node nd then
    concat (getLeafIds nd.left) (getLeafIds nd.right)
  else []
end

-- Sorted int list -> comma-separated string, e.g. [2,3,4] -> "2,3,4"
let intListStr = lam ids.
  let sorted = sort (lam a. lam b. subi a b) ids in
  foldl (lam acc. lam i.
    let s = int2string i in
    if null acc then s else join [acc, ",", s]
  ) "" sorted

-- Forest (list of Trees) -> canonical partition string.
-- Each component's IDs are sorted; components sorted by minimum ID.
-- Example: "0|1|2,3|4,5,6,7,8,9,10,11"
let forestPartStr = lam trees.
  let comps = map (lam t. sort (lam a. lam b. subi a b) (getLeafIds t)) trees in
  let byMin = sort (lam a. lam b. subi (get a 0) (get b 0)) comps in
  foldl (lam acc. lam c.
    let cs = intListStr c in
    if null acc then cs else join [acc, "|", cs]
  ) "" byMin

-- Unconstrained cluster with per-step weight AND partition tracking.
-- [PART] is written BEFORE weight/resample, capturing the proposed
-- new forest for each particle (pre-resample diversity).
-- [STEP] is written immediately after, also before resample.
recursive
let clusterFreeForests = lam q. lam trees. lam maxAge. lam seqLen. lam n. lam wc:WriteChannel.
  if eqi n 1 then trees else
  let pairs = pickpair n in
  let leftChild  = get trees pairs.0 in
  let rightChild = get trees pairs.1 in
  let t = assume (Exponential 10.) in
  let age = addf t maxAge in
  let ps = map (lam c. matTranspose (matExpExn (matScale (subf age (getAge c)) q))) [leftChild, rightChild] in
  let leftPost  = applyPRows (get ps 0) (getMsg leftChild) in
  let rightPost = applyPRows (get ps 1) (getMsg rightChild) in
  let node_msg  = matElemMulExn leftPost rightPost in
  let lw_left   = total_loglikes (getMsg leftChild) in
  let lw_right  = total_loglikes (getMsg rightChild) in
  let lw_node   = total_loglikes node_msg in
  let incrW = subf lw_node (addf lw_left lw_right) in
  -- The children leave the forest here for good; `stripMsg` drops their
  -- partial-likelihood matrices -- only forest roots are read for messages.
  let parent = Node {age=age, msg=node_msg, left=stripMsg leftChild, right=stripMsg rightChild, lastWeight=0.0} in
  let lo = mini pairs.0 pairs.1 in
  let hi = maxi pairs.0 pairs.1 in
  let new_trees = join ([slice trees 0 lo, slice trees (addi lo 1) hi, slice trees (addi hi 1) n, [parent]]) in
  -- Write proposed partition (pre-resample: all N particles visible)
  fileWriteString wc (join ["[PART] n=", int2string n, " part=", forestPartStr new_trees, "\n"]);
  fileWriteString wc (join ["[STEP] n=", int2string n, " incr=", float2string incrW, "\n"]);
  weight (negf lw_left);
  weight (negf lw_right);
  weight lw_node;
  resample;
  -- One line per SURVIVING particle. Carries both the forest (for the on-track test:
  -- can this particle still form the (Tarsius,Lemur) clade?) and incrW, which is
  -- unique per particle with probability 1 and so identifies which pre-resample
  -- particle a survivor is a copy of. new_trees and incrW are both still in scope.
  fileWriteString wc (join ["[POST] n=", int2string n,
               " incr=", float2string incrW,
               " part=", forestPartStr new_trees, "\n"]);
  clusterFreeForests q new_trees age seqLen (subi n 1) wc
end

let modelFreeForests = lam trees. lam seqLength. lam q. lam wc:WriteChannel. lam initWeight.
  weight initWeight;
  clusterFreeForests q trees 0.0 seqLength (length trees) wc

mexpr

let q = [negf 1., divf 1. 3., divf 1. 3., divf 1. 3.,
 divf 1. 3., negf 1., divf 1. 3., divf 1. 3.,
 divf 1. 3., divf 1. 3., negf 1., divf 1. 3.,
 divf 1. 3., divf 1. 3., divf 1. 3., negf 1.] in
let q:Mat Float = matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64 q) in
let trees:[Tree] = buildForest data [] 0 (length data) seqLength in
let initWeight = foldl (lam acc. lam l. foldl (lam acc. lam s. if eqi s 4 then acc else addf acc (log 0.25)) acc l) 0. data in

match fileReadLine fileStdin with Some info in
match strSplit ":" info with [p, filenameSteps, filenameTl, filenameSp] in

match fileWriteOpen filenameSteps with Some wc in
let model = (lam. modelFreeForests trees seqLength q wc initWeight) in
let dist = infer (BPF {particles = floorfi (string2float p), cps="partial"}) model in
fileWriteFlush wc;
fileWriteClose wc;

postProcessTree dist filenameTl filenameSp true
