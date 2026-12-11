# Eight-point sets with distinct centered subset sums modulo 420

Exactly **11,040 affine classes** of generating eight-point sets in the cyclic group of order 420 have only nonunit pair differences and distinct subset sums about every center. Here generation means that the differences span the group. At a center *a*, the 128 sums come from subsets of the seven other points, with *a* subtracted from each selected point. Two sets are equivalent if one is the image of the other under multiplication by a unit followed by translation.

| Inventory | Count |
| --- | ---: |
| Classes with a difference having gcd 3 with 420 | 10,221 |
| Remaining classes | 819 |
| Distinct eligible sets containing zero | 8,442,112 |
| Distinct eligible sets over all translations | 443,210,880 |
| Classes with affine stabilizer of order 1, 2, or 3 | 10,947 / 86 / 7 |

For example, `{0,2,5,12,26,32,86,194}` satisfies all conditions. Among the 11,040 representatives, each has a center that rules out every possible ninth point compatible with the nonunit-difference condition. Across the representatives this accounts for 1,276,696 extensions. For 11,039 representatives, one center's signed sums already attain all 420 residues. A signed sum with coefficients from `{-1,0,1}` is the difference of two ordinary subset sums. It certifies a collision when the new point, measured from that center, equals this difference.

Even if the new point can have unit differences with the original points, every extension collides at an original center. The sole class requiring two centers to cover the entire group is represented by `{0,2,7,10,58,210,322,402}`, and its centers 0 and 2 suffice. The other 11,039 classes require only one center each.

These computations give eight as the maximum size under these hypotheses. To apply the extension check to a larger generating set, translate a point to zero. For each prime dividing 420, retain a point that is nonzero modulo that prime. These points and zero use at most five slots, so they can be extended inside the set to a generating eight-point subset. Pairwise nonunit differences and the absence of subset-sum collisions both pass to subsets.

## How the census covers the group

Any difference with gcd 3 can be carried to 3 by a unit. Enumerating from the marked pair `{0,3}` gives 83,912 eight-point sets. A positive subset-sum search and an independent signed-difference search give the same sorted inventory.

Without a gcd-3 difference, a generating set with pairwise nonunit differences has a difference with gcd 5 or 15. Otherwise each pair would be congruent modulo 2 or modulo 7. A pair of opposite parity must then share its residue modulo 7, and every other point shares this residue with the opposite-parity member of that pair. A single parity or a single residue modulo 7 prevents generation. This justifies the complementary marked pairs `{0,5}` and `{0,15}`. The corresponding counts are 15,980 and 16,984; a class may occur in both. Independent positive and signed searches from ten additional normalized triples recover the same 819 classes.

The classifier enumerates unit multiples of every translation through zero and removes duplicate representatives. A second computation uses cyclic gap sequences to check inequivalence and the order of every stabilizer. Every representative passes a direct check of the 128 subset sums at each of its eight centers. This archive records a computational exhaustion. The original capacity reduction is due to @holoiii. [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/141109)

## Reproduce

From the extracted archive, run these commands with Python 3.10 or newer and a C compiler available as `clang`, `gcc`, `cc`, or the executable named by `CC`.

```shell
python census/check.py --signed
python cover/anchor_cover.py census/census.json cover/reproduced.json
python cover/arbitrary_ninth.py census/census.json cover/reproduced-arbitrary.json
```

The first command reconstructs the three marked-pair searches, all affine classes, and their stabilizers in a temporary directory. It compares the results with the supplied inventory. The second and third commands check the ninth-point computations by regenerating the ordinary subset sums. Their outputs should match `cover/result.json` and `cover/arbitrary.json` as JSON objects.

`census/census.json` lists the representatives and stabilizers. Its SHA-256 is `53e0254a07065b71116d9d32fad16ba71e4df35d1dfaeb7ecddfd42cadaa8ea3`. The sorted `census/fixed-pair.csv` uses LF line endings and has SHA-256 `73894182ad713407fa48cb2848f65eea536d07e4bc4f2b9539ccd1e55f5eec02`. The remaining hashes are in `manifest.json`.
