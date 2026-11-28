# Finite bounds for six-term arithmetic progressions

These certificates give 27 lower bounds for the maximum size of a subset of the integers from 1 through N with no six-term arithmetic progression of positive common difference. The largest improvement over the comparison table is two elements. A single 163-element set works at N = 281, 282, 283 and 284, where the comparison bound was 161. A 164-element set works at N = 286. The exact maxima at these lengths remain undetermined by these certificates.

## Comparison and construction

The 151 starting witnesses cover every N from 160 through 310. We compared each result both to the same-length witness and to every contiguous restriction of a larger witness or unchanged embedding of a smaller one. All 27 rows improve this stronger comparison. The comparison applies to this specific published table. [yhay81's starting witnesses](https://github.com/yhay81/open-math-agents/blob/c0f1d7ba07b183859af1aaa63b0534aaa67da8a9/research/erdos142/FiniteValues.lean)

The search translated, reflected and cropped starting sets, then tried deleting up to two selected points and inserting compatible replacements. Each row of `witnesses.csv` records the interval, the two comparison bounds, the new cardinality and a decimal integer mask. Bit i represents the integer i. Sixteen distinct masks suffice for the 27 intervals.

## Reproduction

Run `python verify.py` with Python 3.10 or later. The standard-library verifier checks all 151 starting masks and the 27 new rows. For the new rows it enumerates 174,167 choices of a first term and a positive common difference, checks that every progression misses at least one selected point, and checks the claimed cardinality and comparison.

With formal-conjectures at the pinned revision below and its dependencies built, run `lake env lean /path/to/ProgressionMask.lean` from that checkout. The lemmas apply to the original extremal function `Erdos142.r`. The proof intersects the mask with its shifts to test each common difference. Lean 4.33.1 checked all 27 bounds; each uses only `propext`, `Classical.choice` and `Quot.sound`. The audit output is in `kernel-audit.txt`. [Pinned project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

`Boundary.lean` formalizes a separate classical finite case. For k at least two, the largest k-term-progression-free subset of [1, 2k−1] has size 2k−2 for odd k and 2k−3 for even k. The single point k meets every progression precisely in the odd case. For even k the two points 1 and k suffice, and one point cannot meet every progression. The theorem `Erdos142Boundary.maxCard_boundary` passed the same axiom check. [Classical mixed van der Waerden calculation](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/othervdwbook.pdf#page=84)
