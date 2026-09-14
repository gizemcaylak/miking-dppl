include "ext/file-ext.mc"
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

-- Streaming form of branchLengthRes: writes each record straight to the
-- channel instead of folding the whole file into one string first. The old
-- form kept the entire output live in memory (and re-copied the accumulator
-- on every particle, so it was quadratic); at N = 20000 that transient was
-- ~26% of peak RSS. Byte-for-byte the same output.
-- Emits each piece straight to the channel instead of building the record as
-- one concatenated string first. `join`/`strJoin` over ropes was measured at 77%
-- of the whole output cost (2.45 s of 3.18 s on coalescent/data64_1008 at
-- N=1000); float2string and the writes themselves are the remaining 23%.
-- Byte-for-byte the same output: the separator is emitted before every element
-- except the first, which is exactly what strJoin produces.
let branchLengthWrite = lam write. lam treeSamples. lam weights.
	iter2 (lam tree. lam w.
		let branchLens:[Float] = branchLengths (get tree 0) [] in
		write "[ ";
		iteri (lam i. lam b.
			(if gti i 0 then write ", " else ());
			write (float2string b)) branchLens;
		write " ]";
		write " "; write (float2string w); write "\n"
	) treeSamples weights

-- Post-order walk: (leaf set, [(node age, split)]), left subtree, right
-- subtree, then the node itself.
recursive
let collectSplitsAged = lam tree.
  match tree with Leaf l then
    ([l.id], [])
  else match tree with Node n then
    match collectSplitsAged n.left with (leftLeaves, leftSplits) in
    match collectSplitsAged n.right with (rightLeaves, rightSplits) in
    let thisLeaves = join [leftLeaves, rightLeaves] in
    (thisLeaves, join [leftSplits, rightSplits, [(n.age, thisLeaves)]])
  else error "unexpected"
end

-- (leaf set, splits) with the splits in MERGE ORDER: by node age, so the first
-- split is the first merge and the root is last. Each split still lists its left
-- child's leaves before its right child's. Equal ages (a zero-length branch) keep
-- post-order position, which puts a child before its parent. sp files written
-- before this change are in post-order instead; history_utils reads both.
let collectSplits = lam tree.
  match collectSplitsAged tree with (leaves, aged) in
  let indexed = mapi (lam i. lam s. (s.0, i, s.1)) aged in
  let cmp = lam a. lam b.
    if ltf a.0 b.0 then negi 1 else if gtf a.0 b.0 then 1 else subi a.1 b.1 in
  (leaves, map (lam s. s.2) (sort cmp indexed))
let printIntList = lam xs:[Int].
  join ["[", strJoin "," (map int2string xs), "]"]

let splitPrint =  lam treeSamples. lam weights. foldl2 (lam acc. lam tree. lam w. 
	match collectSplits (get tree 0) with (_, splits) in
	let splits:[[Int]] = splits in
	let splits = join ["[", strJoin "," (map (lam split. printIntList split) splits),"]"] in
	join [acc, splits," ", float2string w, "\n"]
) "" treeSamples weights

-- Streaming form of splitPrint; see branchLengthWrite.
-- As branchLengthWrite: stream the pieces rather than concatenating them.
let splitWrite = lam write. lam treeSamples. lam weights.
	iter2 (lam tree. lam w.
		match collectSplits (get tree 0) with (_, splits) in
		let splits:[[Int]] = splits in
		write "[";
		iteri (lam i. lam split.
			(if gti i 0 then write "," else ());
			write "[";
			iteri (lam j. lam x.
				(if gti j 0 then write "," else ());
				write (int2string x)) split;
			write "]") splits;
		write "]";
		write " "; write (float2string w); write "\n"
	) treeSamples weights

let postProcessTree = lam dist. lam tlFilename. lam splitFilename. lam consNC.
	match distEmpiricalSamples dist with (treeSamples, weights) in
	(match fileWriteOpen tlFilename with Some wc then
	  let write = fileWriteString wc in
	  (if consNC then write (join [(float2string (distEmpiricalNormConst dist)),"\n"]) else ());
	  branchLengthWrite write treeSamples weights;
	  fileWriteFlush wc; -- Not needed here, just testing the API
	  fileWriteClose wc;
	  ""
	else error "Error writing to file.");
	match fileWriteOpen splitFilename with Some wc then
	  let write = fileWriteString wc in
	  (if consNC then write (join [(float2string (distEmpiricalNormConst dist)),"\n"]) else ());
	  splitWrite write treeSamples weights;
	  fileWriteFlush wc; -- Not needed here, just testing the API
	  fileWriteClose wc;
	  ""
	else error "Error writing to file."