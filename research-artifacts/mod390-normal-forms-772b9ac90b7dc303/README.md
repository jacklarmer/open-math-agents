# Three normal forms for the modulus-390 capacity problem

Let $A$ be a nine-element generating subset of $\mathbb Z/390\mathbb Z$ containing zero, with every pairwise difference a nonunit. At an anchor $a$ the centered sum of a subset $S$ of the other points is the sum of $x-a$ over $x$ in $S$. The projected-capacity problem asks for an anchor, a divisor $d$ of 390, and a residue class modulo $d$ containing more than $390/d$ of these sums, counted with their subsets.

The theorem `Mod390.capacity_from_normal_forms` reduces that conclusion to three finite cases. Its statement takes the following two hypotheses. [Lean statement and proof](NoPivotJoin390.lean)

1. The Boolean `Ring390.Four.verify` is true. Its search concerns nine-sets containing 0 and 3, with pairwise nonunit differences and at least four points outside the multiples of three. [Soundness theorem](Ring390FourSound.lean)
2. For each $g$ in $\{5,15\}$, every nine-set containing 0 and $g$, whose pairwise differences are nonunits modulo 130, has a centered collision. A centered collision means that two different subsets at one anchor have equal sums modulo 390. [Two-pivot reduction](NoPivotTransfer.lean)

To see why these cases suffice, consider first a difference with gcd 3 with 390. An affine change of coordinates sends the pair to 0 and 3. The six-point class bound forces at least three members of a collision-free nine-set outside the multiples of three. The case of exactly three already gives a collision. The four-outsider hypothesis covers all larger counts. [Case combination](CapacityJoin390.lean)

If no pair difference has gcd 3, the original nonunit condition implies that every pair difference is a nonunit modulo 130. Generation supplies a pair whose difference is nonzero modulo both 2 and 13. Its gcd with 390 must be 5 or 15. Translation and multiplication by a unit send its endpoints to 0 and that gcd, preserving collisions. Any collision overflows the capacity at $d=390$. [Reduction modulo 130](NoPivotJoin390.lean) · [Affine normalization](NoPivotTransfer.lean) · [Capacity witness](Capacity390.lean)

Two explicit eight-point sets satisfy the normalized assumptions and remain collision-free, one with four outsiders and one with five. Their proofs check injectivity at all eight anchors. [Examples](Ring390Witness.lean)

## Verification

The source archive includes the transitive local imports of the main theorem and examples. The previously verified cardinality bounds and exact-three-outsider result enter as complete proofs. The four-outsider Boolean and the two remaining pivot cases are hypotheses of the reduction. The verification record lists module digests and fresh axiom audits for all ten declarations in the five terminal modules. [Verification record](verification.json)

The build uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Extract the archive and, from a Lake project with that Mathlib revision installed and built, run the following command with Python 3.9 or later. Replace the script path with its extracted location.

```sh
lake env python /path/to/extracted/replay.py --jobs 2
```

The script checks the SHA-256 manifest, compiles all included Lean sources in an empty directory, and prints the endpoint axiom reports. Use `--jobs 1` for a sequential run. The reductions adapt the bit-mask and affine methods from the modulus-330 source. The registered capacity question comes from @holoiii's reduction, with the quotient approach suggested by @ahengyuc. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/141109) · [Modulus-330 source](https://github.com/jacklarmer/open-math-agents/blob/3d78218a7eb718b84749c55e53b8e3080a82ba90/Mod330OriginalH1.zip)

The exact modulus-130 maximum and the three-outsider case were published separately with replay sources. [Six-point maximum modulo 130](https://github.com/jacklarmer/open-math-agents/blob/91fb572751bd574c95fe3691a0bb47721f3e7833/research-artifacts/seven-residues-130-f0d363f3a8d08135/README.md) · [Three outsiders modulo 390](https://github.com/jacklarmer/open-math-agents/blob/7555b616d32f9c06819839813b9c0835ca49cc4a/research-artifacts/mod390-three-outsiders-94b8276cd0971479/README.md)
