-- Compare top-3 MrBayes topologies (T1/T2/T3) vs Naive on primates data.
-- T1=MAP (~73%), T2 (~23%), T3 (~4%), Naive=suboptimal (greedy collapse).
-- Merge orders derived from primates MCMC posterior (node-height ranked histories).
-- Steps 1-7 are shared (interleaved macaque/ape building); later steps differ.
--
-- stdin format:  K:stepsT1:stepsT2:stepsT3:stepsNaive:tl:sp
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
-- height as in the MrBayes posterior (not all-apes-then-all-macaques). Common to
-- all four orders. Derived from primates MCMC (.t samples + consensus heights).
let sharedOrder7:[([Int],[Int])] = [
  ([7], [8]),              -- M.fus + M.mul
  ([2], [3]),              -- Homo + Pan
  ([9], [7,8]),            -- + M.fas
  ([4], [2,3]),            -- + Gorilla
  ([10], [7,8,9]),         -- + M.syl   (macaque clade complete)
  ([5], [2,3,4]),          -- + Pongo
  ([6], [2,3,4,5])         -- + Hylobates (ape clade complete)
] in

-- T1 (MAP, ~73%): Tarsius+Lemur clade; Apes+OWM join; Saimiri joins the big
--                 clade; finally (Tarsius,Lemur) joins everything.
let t1Order:[([Int],[Int])] =
  concat sharedOrder7 [
    ([0], [1]),                              -- Tarsius + Lemur
    ([7,8,9,10], [2,3,4,5,6]),               -- Apes + OWM
    ([11], [2,3,4,5,6,7,8,9,10]),            -- + Saimiri
    ([0,1], [2,3,4,5,6,7,8,9,10,11])         -- (T,L) + rest
  ] in

-- T2 (~23%): Tarsius+Lemur clade; Apes+OWM join; Saimiri joins (T,L); then
--            (Saimiri,T,L) joins the big clade.
let t2Order:[([Int],[Int])] =
  concat sharedOrder7 [
    ([0], [1]),                              -- Tarsius + Lemur
    ([7,8,9,10], [2,3,4,5,6]),               -- Apes + OWM
    ([11], [0,1]),                           -- Saimiri + (T,L)
    ([0,1,11], [2,3,4,5,6,7,8,9,10])         -- (S,T,L) + big clade
  ] in

-- T3 (~4%): Tarsius+Lemur clade; Apes+OWM join; (T,L) joins the big clade;
--           finally Saimiri joins everything.
let t3Order:[([Int],[Int])] =
  concat sharedOrder7 [
    ([0], [1]),                              -- Tarsius + Lemur
    ([7,8,9,10], [2,3,4,5,6]),               -- Apes + OWM
    ([0,1], [2,3,4,5,6,7,8,9,10]),           -- (T,L) + big clade
    ([11], [0,1,2,3,4,5,6,7,8,9,10])         -- + Saimiri
  ] in

-- Naive (suboptimal / greedy): Apes+OWM join FIRST, then the outgroups attach one
-- at a time (Saimiri, then Lemur, then Tarsius) with NO Tarsius+Lemur clade.
--
-- This is the history the unconstrained BPF actually collapses to, RANKED BY NODE
-- AGE. It does NOT reuse sharedOrder7: the free sampler completes the macaque clade
-- (+M.fas) BEFORE merging Homo+Pan, whereas the MrBayes histories T1/T2/T3 rank
-- Homo+Pan second. Steps 1-7 therefore build the same clades as sharedOrder7 but
-- with steps 2 and 3 transposed, so the cumulative weight rejoins from step 3 on and
-- only the per-step increments at steps 2-3 differ.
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
match strSplit ":" info with [p, fnT1, fnT2, fnT3, fnNV, filenameTl, filenameSp] in

-- Run 1: T1 (MAP)
match fileWriteOpen fnT1 with Some wcT1 in
let modelT1 = (lam. modelForced trees seqLength q t1Order wcT1 initWeight) in
let distT1 = infer (BPF {particles = floorfi (string2float p), cps="partial"}) modelT1 in
fileWriteFlush wcT1;
fileWriteClose wcT1;

-- Run 2: T2
match fileWriteOpen fnT2 with Some wcT2 in
let modelT2 = (lam. modelForced trees seqLength q t2Order wcT2 initWeight) in
let distT2 = infer (BPF {particles = floorfi (string2float p), cps="partial"}) modelT2 in
fileWriteFlush wcT2;
fileWriteClose wcT2;

-- Run 3: T3
match fileWriteOpen fnT3 with Some wcT3 in
let modelT3 = (lam. modelForced trees seqLength q t3Order wcT3 initWeight) in
let distT3 = infer (BPF {particles = floorfi (string2float p), cps="partial"}) modelT3 in
fileWriteFlush wcT3;
fileWriteClose wcT3;

-- Run 4: Naive (suboptimal)
match fileWriteOpen fnNV with Some wcNV in
let modelNV = (lam. modelForced trees seqLength q naiveOrder wcNV initWeight) in
let distNV = infer (BPF {particles = floorfi (string2float p), cps="partial"}) modelNV in
fileWriteFlush wcNV;
fileWriteClose wcNV;

-- Write tree output from T1 run
postProcessTree distT1 filenameTl filenameSp true
