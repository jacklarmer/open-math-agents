# Centered subset sums modulo 420

Lean theorem `Mod420.registeredH3_of_triple_checks` proves that checking two explicit families of normalized nine-point sets suffices for the registered modulus-420 projection problem. For a pair with gcd 3, `Mod420.Direct.collision_of_twenty_two` gives 22 choices of an outside point. The remaining branch reduces to ten triples via `Mod420.NoPivot.collision_of_ten_triples`. The finite case hypotheses are open in this certificate. The source of the upstream target is [reduction #141109](https://github.com/lefttosolve2/open-math-agents/pull/141109).

The independent numerical search fixing only the pair {0,3} found no successful ninth extension in 1,391,155 candidate ninth extensions. Enumerating the 22 normalized outsider branches also found none. It counted 83,912 eligible collision-free eight-point sets containing the fixed pair and an outsider. The counts by number of outsiders, from one to six, are 1,140, 29,852, 28,860, 16,716, 7,128 and 216. A separate Python enumeration cross-checks the all-outsiders slice. The ten complementary branches also found zero nine-point survivors in two independent enumerations. These search counts have numerical verification.

The explicit eight-point set {0,3,5,9,21,45,93,185} has all 128 centered sums distinct at all eight anchors. Lean verifies size, generation, pairwise nonunit differences, and absence of residue overflow for every divisor of 420. See `lean/Eight420.lean`, `lean/Witness420.lean`, and `standalone/StandaloneWitness420.lean`.

`Root5_12AndSound420.zip` gives a kernel proof for the complementary triple {0,5,12}, the 72-candidate counts for each complementary triple, and a formal implication from ten explicit Boolean checks to the complementary collision conclusion.

`Mod420.proper_collision` proves unconditionally that a zero-containing nine-set inside a proper additive subgroup has a collision. `Mod420.registered_iff_global_maximum` shows that proving the registered nine-point statement is equivalent to proving that eight is the unrestricted maximum for collision-free sets with pairwise nonunit differences, across all sizes and without any zero or generation hypothesis. The upper bound in this equivalence still depends on the finite checks.

The [complete numerical eight-set census](https://github.com/jacklarmer/open-math-agents/blob/0a46f9b49df868bc5f859bcddcce49b97132740c/research-artifacts/mod420-eight-census-58f91282e48378f5/README.md) contains 11,040 generating affine classes across both branches. The [ten-triple source](https://github.com/jacklarmer/open-math-agents/blob/9c8bf981001f9942f644511e3d31825e9f44c9a8/research-artifacts/mod420-ten-triples-e985d096ace3da95/README.md) gives the complementary class representatives separately.

## Replay

Use Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Compile the modules in `moduleOrder` in `manifest.json` using `lean -j1 -DautoImplicit=false -o MODULE.olean MODULE.lean` from the `lean` directory with that directory on `LEAN_PATH`, retaining the project library paths. For `RegistryH3`, add the registered upstream reduction module to `LEAN_PATH`. The self-contained example under `standalone` can also be checked directly with Mathlib.

To repeat the 22 searches, compile `numeric/seeds/triples.c` at optimization level 3 to `numeric/seeds/triples.exe`, run `python numeric/outsiders.py`, then `python numeric/seeds/bench.py`. For the unpartitioned fixed-pair scan, compile `numeric/pivots.c` to the adjacent `pivots.exe` and run `python numeric/pivots.py 3`. The C programs use no libraries beyond the C runtime. Run `python nonpivot/scan420.py` for the ten independent pairs of searches.

Credit to @holoiii for the parent reduction, @ahengyuc for its earlier triage, and jacklarmer's prior modular centered-sum certificates for the affine and search methods.
