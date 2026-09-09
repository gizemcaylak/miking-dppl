-- Compare MAP-forced vs unconstrained (free order) SMC on primates data.
-- Both use the original weighting scheme (total_loglikes with 0.25).
--
-- stdin format:  K:steps_map:steps_free:tl:sp
-- Species IDs: 0=Tarsius 1=Lemur 2=Homo 3=Pan 4=Gorilla 5=Pongo
--              6=Hylobates 7=M.fus 8=M.mul 9=M.fas 10=M.syl 11=Saimiri

include "../../data/primates_pruned.mc"
include "../models/coalescent-original-forced.mc"
include "../../helper/buildTree.mc"
include "../../helper/postProcess.mc"

-- Random pair picker (not in coalescent-original-forced.mc)
let pickpair = lam n.
  let i = assume (UniformDiscrete 0 (subi n 1)) in
  let j = assume (UniformDiscrete 0 (subi n 2)) in
  if lti j i then (i,j) else (i,addi j 1)

-- Unconstrained cluster with per-step incremental weight tracking
recursive
let clusterFree = lam q. lam trees. lam maxAge. lam seqLen. lam n. lam wc:WriteChannel.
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
  fileWriteString wc (join ["[STEP] n=", int2string n, " incr=", float2string incrW, "\n"]);
  -- Build the new forest BEFORE the resample checkpoint. Under `cps=partial`
  -- the continuation captures only what is still free after `resample`, so
  -- doing this first lets `trees` and both children die here instead of
  -- surviving the checkpoint. `stripMsg` drops each child's partial-likelihood
  -- matrix as it leaves the forest -- only forest roots are ever read again.
  let parent = Node {age=age, msg=node_msg, left=stripMsg leftChild, right=stripMsg rightChild, lastWeight=0.0} in
  let lo = mini pairs.0 pairs.1 in
  let hi = maxi pairs.0 pairs.1 in
  let new_trees = join ([slice trees 0 lo, slice trees (addi lo 1) hi, slice trees (addi hi 1) n, [parent]]) in
  weight (negf lw_left);
  weight (negf lw_right);
  weight lw_node;
  resample;
  -- One line per SURVIVING particle (see coalescent-original-forced.mc). For the
  -- unconstrained arm this is the key measurement: pre-resample the population is
  -- spread over all C(n,2) candidate pairs and logmeanexp pays log C(n,2) of
  -- proposal dilution; post-resample only the retained merge is left.
  fileWriteString wc (join ["[POST] n=", int2string n,
               " incr=", float2string incrW, "\n"]);
  clusterFree q new_trees age seqLen (subi n 1) wc
end

let modelFree = lam trees. lam seqLength. lam q. lam wc:WriteChannel. lam initWeight.
  weight initWeight;
  clusterFree q trees 0.0 seqLength (length trees) wc

mexpr

let q = [negf 1., divf 1. 3., divf 1. 3., divf 1. 3.,
 divf 1. 3., negf 1., divf 1. 3., divf 1. 3.,
 divf 1. 3., divf 1. 3., negf 1., divf 1. 3.,
 divf 1. 3., divf 1. 3., divf 1. 3., negf 1.] in
let q:Mat Float = matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64 q) in
let trees:[Tree] = buildForest data [] 0 (length data) seqLength in
let initWeight = foldl (lam acc. lam l. foldl (lam acc. lam s. if eqi s 4 then acc else addf acc (log 0.25)) acc l) 0. data in

-- Full MAP (MrBayes T1) merge order, all 11 steps. OWM+Ape clades built
-- interleaved by node height (posterior order), then outgroups.
let mapOrder:[([Int],[Int])] = [
  ([7], [8]),                        -- M.fus + M.mul
  ([2], [3]),                        -- Homo + Pan
  ([9], [7,8]),                      -- + M.fas
  ([4], [2,3]),                      -- + Gorilla
  ([10], [7,8,9]),                   -- + M.syl
  ([5], [2,3,4]),                    -- + Pongo
  ([6], [2,3,4,5]),                  -- + Hylobates
  ([0], [1]),                        -- Tarsius + Lemur
  ([7,8,9,10], [2,3,4,5,6]),         -- Apes + OWM
  ([11], [2,3,4,5,6,7,8,9,10]),      -- + Saimiri
  ([0,1], [2,3,4,5,6,7,8,9,10,11])   -- (T,L) + rest
] in

match fileReadLine fileStdin with Some info in
match strSplit ":" info with [p, filenameStepsMAP, filenameStepsFree, filenameTl, filenameSp] in

-- Run 1: MAP-forced order
match fileWriteOpen filenameStepsMAP with Some wcMAP in
let modelMAP = (lam. modelForced trees seqLength q mapOrder wcMAP initWeight) in
let distMAP = infer (BPF {particles = floorfi (string2float p), cps="partial"}) modelMAP in
fileWriteFlush wcMAP;
fileWriteClose wcMAP;

-- Run 2: Unconstrained (free merge order)
match fileWriteOpen filenameStepsFree with Some wcFree in
let modelFR = (lam. modelFree trees seqLength q wcFree initWeight) in
let distFree = infer (BPF {particles = floorfi (string2float p), cps="partial"}) modelFR in
fileWriteFlush wcFree;
fileWriteClose wcFree;

-- Write tree output from MAP run
postProcessTree distMAP filenameTl filenameSp true
