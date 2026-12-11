# Centered subset-sum collisions modulo 420

Let A be a generating nine-element subset of the cyclic group of order 420 containing zero. Suppose each pair difference is a nonunit and no pair difference has greatest common divisor three with 420. Then some anchor a in A has two different subsets of the other eight elements for which the sums of x − a coincide.

The entry point is `Mod420.NoPivot.collision_without_three` in `Np420TenTripleResult.lean`. The proof normalizes A to a set containing one of ten triples, checks every compatible six-point extension with Lean's kernel, and transports the collision back along the affine map. The earlier finite pruning and parent reduction are due to @holoiii. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/141109)

`Mod420.Check.Triples.Numeric.normalized_root_sizes` proves that each of the ten triples has exactly 72 candidates for the fourth point in the checker's initial pool. The ten pools have 720 entries counted with their seed labels.

## Replay

Extract this archive. From the Left to Solve formal-conjectures checkout with its built Mathlib cache, run the command below, using the absolute path to the extracted script. The project uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

```console
lake env python /path/to/extracted/replay.py --jobs 3
```

The replay verifies the manifest, copies all Lean sources into a fresh temporary directory, compiles each with `-j1 -DautoImplicit=false`, and checks the axiom reports of the three endpoint theorems. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. Reduce `--jobs` if memory is limited. To check just the archive's file hashes, run `python /path/to/extracted/replay.py --hashes-only`.

The separate Python search in `search/scan420.py` checks all ten triples in two ways, by tracking signed differences and by computing ordinary subset sums. The companion `search/census.py` computes affine classes for collision-free generating eight-point sets in the same branch. Both scripts use the Python standard library and can be run from the extracted directory. Outputs include measured runtimes, which can vary between machines.


## A criterion for any additive commutative group

`SubsetSumInsertion.collision_at_old_center_iff` applies to a finite set whose centered sums were distinct at a point a. Adding a new point x produces a collision at a exactly when x − a is the difference of two old subset sums centered at a. The included standalone Lean proof needs only Mathlib. The [signed two-modulus inventory](https://github.com/jacklarmer/open-math-agents/blob/92ed77dff861c06f83639f7117c221050fa9a284/research-artifacts/all-old-center-covers-4a6ca10d54da1915/README.md) applies the criterion to 14,621 eight-point examples.
