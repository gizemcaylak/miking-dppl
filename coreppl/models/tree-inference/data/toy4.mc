-- The classic n=4 toy dataset (same sequences as toydata.mc) in the
-- data = [[Int]] format used by the smc/ benchmark models. No myopic
-- feature: naive SMC matches MrBayes on this dataset, which makes it the
-- clean control for unbiasedness checks of modified weighting schemes.
-- Taxa ids: 0=a 1=b 2=c 3=d
let data = [
[1, 1, 0, 2, 3, 0, 0, 0, 0, 3, 1, 1, 3, 3, 2],
[1, 1, 0, 2, 0, 1, 0, 0, 0, 3, 1, 0, 1, 1, 0],
[0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 2, 0, 3, 3, 0],
[0, 0, 1, 1, 0, 3, 0, 1, 0, 0, 2, 2, 3, 1, 0]
]
let seqLength = 15
