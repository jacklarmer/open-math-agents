# Ten affine representatives modulo 420

Let A be a generating subset of the cyclic group of order 420 that contains zero. Suppose that no difference of two elements is a unit and no such difference has greatest common divisor 3 with 420. The Lean proof in this archive gives an affine image of A containing a triple {0, g, b} from the following list.

| g | b |
|---|---|
| 5 | 12, 26, 54, 68, 82, 124 |
| 15 | 8, 22, 36, 78 |

At an anchor a in A, the centered sum of a subset S of the other elements is the sum of x − a over S, taken modulo 420. Two different subsets with the same sum give a collision. The proof reduces the nine-point collision claim in this branch to the ten triples. Its normalization also applies to sets of other sizes.

Two Python searches independently found zero collision-free nine-point extensions of each triple. One search tracks signed differences of subset sums. The other constructs ordinary subset sums at each anchor. These counts are computational evidence. The included Lean theorems certify the normalization and the implication from the ten cases.

For eight points, the two searches give 819 affine equivalence classes in this branch and 620,928 distinct sets containing zero. Each representative was checked at all eight anchors by enumerating 128 ordinary subsets per anchor. The inventory also agrees when computed from the two pivot pairs without specifying the third point. All counts are restricted to generating sets for which every pair difference has a common factor with 140.

Run `python replay.py` to verify the file hashes, and `python replay.py --lean-project PATH` to recompile with the Left to Solve project cache. Run `python search/scan420.py` and `python search/census.py` to regenerate the two enumerations. The project pin is Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

The original capacity reduction and earlier finite pruning are due to @holoiii. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/141109)
