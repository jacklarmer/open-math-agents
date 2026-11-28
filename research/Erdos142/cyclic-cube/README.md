# A progression-free set of 64,580 residues modulo 20,796,875

This finite construction improves our previous 64,160-point product by 420 points. A separate calculation gives the exact extension limit when all the points of that earlier product are kept in a specified digit order. The asymptotic question in [Erdős problem 142](https://lefttosolve.com/p/Erdos142.erdos_142.variants.three) remains open.

In ordinary integers it gives at least 64,580 elements of the interval from 1 through 20,796,875 with no three distinct elements in arithmetic progression. Take the canonical residues and add one. For each positive integer t, using the cyclic witness independently for each of t base-20,796,875 digits gives at least 64,580<sup>t</sup> elements in an interval of length 20,796,875<sup>t</sup>. Any progression would first have a constant low digit. Removing this digit and dividing by the base gives the same argument at the next place.

## Reproduce the checks

Use Python 3.10 or newer with its standard library and ordinary assertion checking enabled. Run these commands from the directory containing the data files.

```sh
python verify_cube.py
python verify_maximal.py square.json cube.json
python verify_fixed_product.py
```

The first command reconstructs all 64,580 residues. It checks both base sets and tests every added point against every point in the finished construction. The second verifies inclusion maximality of the square and cube witnesses. Adding any outside residue to either set creates a progression. The third command enumerates all possible single additions to the earlier fixed product, proves its extension limit, and checks an explicit set attaining it.

## The shifted construction

Write a residue as `a + 275y`, where the low digit `a` lies between 0 and 274 and the high digit `y` is taken modulo 75,625. Write D for Gavin Theobald's 40-element cyclic progression-free seed modulo 275 and S for the 1,610-element square witness. The file `square.json` lists D, a shift for each of its 40 digits, and the extra residues. For a low digit d with shift t, the 40 points in its row are d + 275((b + t) mod 275) for b in D. The seed is recorded in [J. Wróblewski's database](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT).

To find the square, allow both the 40 shifts and the heights of the new points to vary. For a proposed new point, project each possible progression with two original rows modulo 275. If the new point is the midpoint, its adjusted doubled height must lie outside D + D. The four missing residues are 37, 92, 202 and 257. If the new point is an endpoint, its adjusted height must equal 211, the sole residue missing from 2D − D. These necessary exclusions give linear congruences in the shifts and heights. The four midpoint choices coincide modulo 55, so the search can first solve linear systems modulo 5 and 11, then lift the solution to 275 and test the remaining choices. A separate pair check on the resulting square also rules out progressions involving several new points.

Set q = 211. Exhaustive calculation on D shows q lies outside 2D − D. Consequently, if q and two old low digits form a progression, q must be its midpoint. The involution sending a to 2q − a modulo 275 pairs the old digits into 20 disjoint pairs. For each pair a < b, place a copy of S over a and a copy of uS + c over b, where u = 1 and c = (2q − a − b)/275. These are 40 disjoint rows of 1,610 elements. A progression using only these rows would project to a single digit of D and would then give a progression within an affine copy of S.

Let U be the 180-element set in `cube.json`. It is progression-free modulo 75,625 and disjoint from S + uS. Insert q + 275(z/2) for each z in U, with division by two taken modulo 75,625. If one of these new points were the midpoint of two old points, cancellation of the pair's carry c would give z in S + uS. If two of a progression's low digits equal q, the third must also equal q since 275 is odd. That case is excluded by progression-freeness of U. These checks give 40 × 1,610 + 180 = 64,580 points.

The same reasoning works with a progression-free low digit set D in any odd modulus m and a progression-free high set S in any odd modulus n. Pick q outside 2D − D. The pairs of distinct elements of D with sum 2q form a matching. Align each paired row as above with a unit u modulo n and place any translate of S in each unmatched row. Every progression-free subset U of the complement of S + uS gives a progression-free set of size |D|·|S| + |U| in the cyclic group of order mn.

## Exact extension limit for the fixed product

Let T be our earlier [1,604-point square](https://github.com/jacklarmer/open-math-agents/blob/7819efdfcaede496b878e9ce398f4d44735ef0b7/research/Erdos142/Cyclic1604.lean). Take P = T + 75,625 D. Exactly 56 outside residues can be added individually. They occur in 14 rows modulo 75,625, each with four high digits in one coset of the subgroup of order five. Every three distinct members of such a coset form a progression in some order. An extension keeping all of P therefore adds at most 28 points. The 28 residues in `fixed-extras.txt` attain the bound, giving a maximum of **64,188** for supersets of P.

## Lean sources

* `Cyclic1610.lean` certifies a set of 1,610 residues modulo 75,625 with Mathlib's `ThreeAPFree` predicate.
* `MidpointLift.lean` proves the abstract criterion identifying the only possible mixed progressions.

These sources were checked against the project's pinned Lean 4.33.1 and Mathlib. The explicit three-digit witness is verified by the Python scripts above.
