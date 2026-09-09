-- Compare MrBayes (correct) vs Naive (wrong) merge orders on primates data.
-- Uses the original weighting scheme (total_loglikes with 0.25 stationary dist).
--
-- stdin format:  K:steps_mrbayes:steps_naive:tl:sp
-- Species IDs: 0=Tarsius 1=Lemur 2=Homo 3=Pan 4=Gorilla 5=Pongo
--              6=Hylobates 7=M.fus 8=M.mul 9=M.fas 10=M.syl 11=Saimiri

include "../../data/primates_pruned.mc"
include "../models/coalescent-original-forced.mc"
include "../../helper/buildTree.mc"
include "../../helper/postProcess.mc"

mexpr

let q = [negf 1., divf 1. 3., divf 1. 3., divf 1. 3.,
 divf 1. 3., negf 1., divf 1. 3., divf 1. 3.,
 divf 1. 3., divf 1. 3., negf 1., divf 1. 3.,
 divf 1. 3., divf 1. 3., divf 1. 3., negf 1.] in
let q:Mat Float = matFromArrExn 4 4 (extArrOfSeq extArrKindFloat64 q) in
let trees:[Tree] = buildForest data [] 0 (length data) seqLength in
let initWeight = foldl (lam acc. lam l. foldl (lam acc. lam s. if eqi s 4 then acc else addf acc (log 0.25)) acc l) 0. data in

-- Shared steps 1-7: build the OWM (macaque) and Ape clades, INTERLEAVED by node
-- height as in the MrBayes posterior (not all-apes-then-all-macaques).
let sharedOrder:[([Int],[Int])] = [
  ([7], [8]),              -- M.fus + M.mul
  ([2], [3]),              -- Homo + Pan
  ([9], [7,8]),            -- + M.fas
  ([4], [2,3]),            -- + Gorilla
  ([10], [7,8,9]),         -- + M.syl   (macaque clade complete)
  ([5], [2,3,4]),          -- + Pongo
  ([6], [2,3,4,5])         -- + Hylobates (ape clade complete)
] in

-- MrBayes (MAP=T1) path: Tarsius+Lemur clade; Apes+OWM join; Saimiri joins the
-- big clade; finally (Tarsius,Lemur) joins everything.
let mrBayesOrder:[([Int],[Int])] =
  concat sharedOrder [
    ([0], [1]),                              -- Tarsius + Lemur
    ([7,8,9,10], [2,3,4,5,6]),               -- Apes + OWM
    ([11], [2,3,4,5,6,7,8,9,10]),            -- + Saimiri
    ([0,1], [2,3,4,5,6,7,8,9,10,11])         -- (T,L) + rest
  ] in

-- Naive (greedy) path: Apes+OWM join FIRST, then outgroups attach one at a time
-- (Saimiri, then Lemur, then Tarsius) with NO Tarsius+Lemur clade.
--
-- This is the history the unconstrained BPF actually collapses to, RANKED BY NODE
-- AGE. It does NOT reuse sharedOrder: the free sampler completes the macaque clade
-- (+M.fas) BEFORE merging Homo+Pan, whereas the MrBayes MAP history ranks Homo+Pan
-- second. Steps 1-7 build the same clades as sharedOrder but with steps 2 and 3
-- transposed, so the cumulative weight rejoins from step 3 on and only the per-step
-- increments at steps 2-3 differ.
--
-- Verified over the 10 unconstrained runs in primates_results/tmp (~1,880 distinct
-- trees): M.fus+M.mul+M.fas is younger than Homo+Pan in 100% of particles, with a
-- strictly positive minimum age gap. See compare_primates_histories.py.
--
-- Worth noting: this prefix is NOT an artefact of the sampler. Ranks 1-7 below are
-- exactly those of T1.h2, the second-most-probable history of the MAP topology
-- (18.8% of the whole posterior, 25.5% within T1). The unconstrained SMC differs
-- from T1.h2 only at ranks 8-10, where it fails to form the Tarsius+Lemur clade.
-- So the collapse is a late-step error, not a wrong start.
let naiveOrder:[([Int],[Int])] = [
    ([7], [8]),                              -- M.fus + M.mul
    ([9], [7,8]),                            -- + M.fas
    ([2], [3]),                              -- Homo + Pan
    ([4], [2,3]),                            -- + Gorilla
    ([10], [7,8,9]),                         -- + M.syl   (macaque clade complete)
    ([5], [2,3,4]),                          -- + Pongo
    ([6], [2,3,4,5]),                        -- + Hylobates (ape clade complete)
    ([7,8,9,10], [2,3,4,5,6]),               -- Apes + OWM
    ([11], [2,3,4,5,6,7,8,9,10]),            -- + Saimiri
    ([1], [2,3,4,5,6,7,8,9,10,11]),          -- + Lemur
    ([0], [1,2,3,4,5,6,7,8,9,10,11])         -- + Tarsius
  ] in

match fileReadLine fileStdin with Some info in
match strSplit ":" info with [p, filenameStepsMB, filenameStepsNV, filenameTl, filenameSp] in

-- Run 1: MrBayes order
match fileWriteOpen filenameStepsMB with Some wcMB in
let modelMB = (lam. modelForced trees seqLength q mrBayesOrder wcMB initWeight) in
let distMB = infer (BPF {particles = floorfi (string2float p), cps="partial"}) modelMB in
fileWriteFlush wcMB;
fileWriteClose wcMB;

-- Run 2: Naive order
match fileWriteOpen filenameStepsNV with Some wcNV in
let modelNV = (lam. modelForced trees seqLength q naiveOrder wcNV initWeight) in
let distNV = infer (BPF {particles = floorfi (string2float p), cps="partial"}) modelNV in
fileWriteFlush wcNV;
fileWriteClose wcNV;

-- Write tree output from MrBayes run
postProcessTree distMB filenameTl filenameSp true
