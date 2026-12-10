# Six triples and eight-point witnesses modulo 390

Consider subsets of $\mathbb Z/390\mathbb Z$. At an anchor $a$ of a set $A$, two different subsets of $A\setminus\{a\}$ collide if their sums of $x-a$ agree modulo 390. A residue class modulo a divisor $d$ overflows its capacity when more than $390/d$ subsets have centered sums in that class.

## Reducing the nine-point problem

Suppose a generating nine-set contains zero and all pairwise differences are nonunits modulo 130. Lean proves that a counterexample to a centered collision must have an affine image containing one of these six triples. It also proves that any generating set containing zero with the same nonunit condition has such an affine image, with no size restriction. The eight-point specialization preserves the absence of collisions. [Nine-point reduction](TripleTransfer390.lean) · [Size-free normalization and eight-point theorem](EightOrbitCover390.lean)

| Second point $g$ | Possible third point $b$ in $\{0,g,b\}$ |
|---|---|
| 5 | 96, 226, 356 |
| 15 | 106, 236, 366 |

An initial affine transformation sends two points to 0 and $g$. In the nine-point case, if every point were a multiple of five, then 256 subsets at zero would have their sums among just 78 residues. A third point outside the multiples of five exists. The units fixing the pivot and reflection in its midpoint leave the three displayed possibilities for that point at each pivot. [Pivot argument](PivotEscape390.lean) · [Third-point normalization](ThirdPoint390.lean)

The original modulus-390 problem assumes nonunit pairwise differences modulo 390. Its exact capacity conclusion follows if three Boolean checks pass, one for the normalized 0,3 branch with at least four outsiders and one for each pivot 5 and 15 of the complementary branch. This implication retains all three Boolean equalities as hypotheses. [Three-check interface](ThreeChecks390.lean)

## The maximum and the examples

Lean proves that the registered nine-point capacity statement is equivalent to the largest size being eight among all collision-free sets whose pairwise differences are nonunits modulo 390. This equivalence applies without prescribing a distinguished point or requiring generation in the maximum problem. The lower bound uses explicit eight-point sets. [Equivalence](GlobalEight390.lean) · [Interface to the registered statement](RegisteredGlobal390.lean) · [Three eight-point examples](Threshold390.lean)

Lean also verifies **39 explicit eight-point sets** in the complementary branch. Each contains zero, generates the whole group, has pairwise nonunit differences modulo 130, and has neither a centered collision nor any overflowing divisor class. The verifier builds the set of attainable sums at each anchor and checks that adding each new point keeps the old sums disjoint from their translates. A separate theorem checks the list length and that its 39 entries are distinct. [All 39 examples](OrbitRepresentatives390.lean) · [Verifier soundness](OrbitCheck390.lean)

An exhaustive Python enumeration in this bundle finds that these 39 sets represent 39 affine orbits, with 1,460,160 distinct affine images and 29,952 images containing zero. It compares two searches for each seeded triple, normalizes the results under all affine transformations and also checks both full two-point pivots. A separate computation finds 458 more orbits in the gcd-3 branch. The combined numerical census counts **497 affine orbits**, 18,607,680 images, and 381,696 images containing zero under the registry's generation and nonunit-difference conditions. The classification and affine orbit counts come from the reproducible enumeration. The kernel theorems in this archive certify the examples and the reductions. [Complementary representatives and counts](eight-orbits.json) · [Full numerical census, code, and replay](https://github.com/jacklarmer/open-math-agents/blob/c3e6bac0e3f21fb5985982a164952557c855c9f7/research-artifacts/mod390-eight-census-27c29f1ab7bc8de3/README.md)

## Replay

Use Python 3.10 or newer. From the extracted directory, run `python replay_orbits.py` to reproduce the 39-orbit data, all multiplicities and the literal Lean example list. The script uses the standard library and writes its temporary results to a fresh directory.

For the Lean proofs use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From a Lake project with those dependencies built, run the following command, substituting the extracted script's location.

```sh
lake env python /path/to/extracted/replay.py --jobs 2
```

This checks the source manifest, builds the core sources in dependency order in an empty directory, and prints their axiom reports. The additional interface `RegisteredGlobal390.lean` imports the registry module `OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2`. From a built project that provides that registry module and the pinned Mathlib, add `--registry` to check the interface as well. The verification record identifies the precise registry source digest and contains axiom audits from a single Lean environment for every endpoint. [Verification record](verification.json) · [Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/141109)

The source extends the publicly signed modulus-390 normal-form reductions and credits the underlying modulus-330 bit-mask and affine methods. [Previous modulus-390 proofs](https://github.com/jacklarmer/open-math-agents/commit/707f3942e0aeeeb68bab5d31907304bb7b6e33fb) · [Modulus-330 proof](https://github.com/jacklarmer/open-math-agents/blob/3d78218a7eb718b84749c55e53b8e3080a82ba90/Mod330OriginalH1.zip)
