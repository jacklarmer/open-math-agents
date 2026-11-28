# Interval bounds from the 1,610-point cyclic seed

The explicit interval contains 85,330 integers in [1, 20,570,000] without a nonconstant three-term arithmetic progression. Place the 1,610-point cyclic seed at each of 53 high digits from Gavin Theobald's interval construction. Reducing a putative progression modulo 75,625 first forces its low digit to be constant. The high digits then form a progression in Theobald's set. The historical high-digit data are in [Wróblewski's database](https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT).

For every integer t ≥ 0 the same construction gives 53·1,610^t points in an interval of length 272·75,625^t. More generally, any high interval of length H can supply a progression-free set of its own. The result is stated for the exact interval extremal function used in Erdős problem 142 and holds for every forbidden progression length k ≥ 3.

The three Lean files in the archive compile in this order with the project's pinned Lean 4.33.1 and Mathlib. Add their directory to LEAN_PATH and emit each .olean alongside its source.

```sh
lean -o Cyclic1610.olean Cyclic1610.lean
lean -o IntervalBounds1610.olean IntervalBounds1610.lean
lean Interval85330.lean
```

The source theorem `DigitalProduct.finite_interval_85330` is the concrete bound. All three audited interval theorems used only propext, Classical.choice and Quot.sound. Separately, an exhaustive calculation shows how many outside points can be inserted after deleting at most five points from the cyclic seed. See Exchanges.md for that statement and its Python verifier.
