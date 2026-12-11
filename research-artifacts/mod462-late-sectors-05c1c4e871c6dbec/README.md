# Certified late sectors modulo 462

Among the 2,397 possible first extra residues for the seventeen normalized
triples (0,3,b), 296 are at least 405. The kernel proves that each of these
sectors has no six-point extension consistent with the centered subset-sum
requirements. Each extension is ordered by increasing residue among its six
additional points. Counts describe the first split of the finite search.

The theorem `Mod462.Triples.Tails.all_late_sectors` certifies all 296 sectors
together. The theorem `gcd_three_of_early` in the same namespace derives the
complete seventeen-root check from the remaining 2,101 earlier sectors.
`collision_of_early` applies it to all nine-point sets with nonunit pairwise
differences and a pair whose difference has gcd three with 462.

Extract the archive, then use Lean 4.33.1 with Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474` and run
`lake env python /path/to/replay.py` in that Mathlib checkout. The replay
checks the manifest and compiles the transitive sources in order. The
single-sector lemmas use `decide +kernel`.

The original modulus-462 capacity reduction and finite pruning were contributed
by @holoiii. [Original capacity reduction](https://github.com/lefttosolve2/open-math-agents/pull/141109)
