# Four outsiders modulo 390

For a subset A of the residues modulo 390, the centered sum at a in A sends a subset S of the remaining points to the sum of x−a over x in S. Suppose A contains 0 and 3, every pair difference has a common factor greater than one with 390, and at least four elements lie outside the multiples of three. The maximum size of A with all centered sums injective at every anchor is eight. In particular, every nine-point A satisfying these assumptions has a centered collision and exceeds a projected subset-count capacity.

The eight-point examples {0,3,5,13,91,175,195,351} and {0,3,5,25,55,125,165,169} realize four and five outsiders respectively. Both generate the full additive group and satisfy every projected subset-count capacity at every anchor. A third generating example, {0,2,10,15,50,54,80,210}, satisfies the same capacities and has no pair difference of gcd 3 with 390.

`Ring390FourClosed.lean` proves the normalized nine-point obstruction and the maximum. `NormalizedCapacity390.lean` gives the capacity conclusion. `Threshold390.lean` verifies the two examples against that same conclusion. Every enumeration equality is proved by the Lean kernel; the 48 `FourPairs` files are independent and can be compiled in parallel.

The manifest supplies the exact Lean and Mathlib revisions, source hashes, dependency order, and public theorem names. Extract the bundle and, from a checkout of Mathlib at that revision using its pinned Lean compiler, run:

```
lake env python path/to/extracted/replay.py --jobs 3
```

The driver checks the hashes, copies the sources into an empty temporary directory, compiles each listed module, and checks the reported axioms of the endpoints. Change `--jobs` to match available memory and CPU capacity.
