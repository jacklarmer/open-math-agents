# Counting extremal twelve-term progression-free sets

There are exactly **4, 13 and 86** maximum twelve-term progression-free subsets of the integer intervals of lengths 123, 124 and 125, respectively. Complementation identifies each such subset with a minimum hitting set, a set of marked integers meeting every twelve-term arithmetic progression of positive common difference. Kullmann’s public table of minimum sizes covers all three lengths. His separate counts of the minimum sets stop at length 122, where the minimum is unique. The counts below extend that count table. [Kullmann’s original tables](https://github.com/OKullmann/oklibrary/blob/92cc7f546893de79295e554d9eecbfdbf660de0f/Experimentation/Investigations/RamseyTheory/VanderWaerdenProblems/Transversals/plans/Datak12.hpp)

| Interval length | Minimum marks | Largest progression-free size | Number of sets | Fixed by reflection | Classes up to reflection |
|---:|---:|---:|---:|---:|---:|
| 123 | 11 | 112 | 4 | 0 | 2 |
| 124 | 12 | 112 | 13 | 3 | 8 |
| 125 | 13 | 112 | 86 | 0 | 43 |

At length 123 the four minimum sets can be described without a computation. Take the ten points 13, 24, …, 112, adjoin either 1 or 12, and include the reflections of the resulting two sets under x ↦ 124−x. All four meet every progression. The exhaustive argument below establishes that the list is complete.

## Exhaustion

Let Lⱼ be a length such that every interval of that length needs at least j marks. For j = 1 through 13, Kullmann gives Lⱼ = 12, 23, 34, 45, 56, 67, 78, 89, 100, 111, 123, 124, 125. Translation makes these same bounds valid on any subinterval. [Source data](https://github.com/OKullmann/oklibrary/blob/92cc7f546893de79295e554d9eecbfdbf660de0f/Experimentation/Investigations/RamseyTheory/VanderWaerdenProblems/Transversals/plans/Datak12.hpp)

Generate the marks in increasing order. Suppose q marks remain to be chosen, including the next point x. Its strict suffix has q−1 available marks, so N−x < L_q. For an upper bound, consider any previous mark y with exactly j−1 intervening marks between y and x. If x > y+Lⱼ, the interval from y+1 through y+Lⱼ would have at most j−1 marks. The same argument works with a sentinel y = 0. Finally, x must occur by the earliest right endpoint among the progressions still unhit, since later marks cannot hit that progression.

The program branches on every integer satisfying these necessary bounds. It accepts a completed tuple exactly when all progressions have been hit. Every hitting set appears on one branch, in its increasing order. Reflection preserves the hitting condition. If s sets are fixed and t sets occur in total, the number of reflection classes is (t+s)/2.

## Reproduction

Place `enumerate_covers.py` with the accompanying `twelve_term.py` in the same directory. The commands below use only Python’s standard library. Append `--list` to print every tuple. A separate implementation using per-residue deadlines and disjoint progression counts returned the same three totals.

    python enumerate_covers.py 123
    python enumerate_covers.py 124
    python enumerate_covers.py 125
