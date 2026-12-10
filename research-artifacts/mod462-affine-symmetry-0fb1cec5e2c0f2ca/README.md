# Affine symmetries of centered subset sums

The set `{0,2,14,35,134,154,200,224}` generates the cyclic group of order 462, and no divisor has an overflowing residue class of centered subset sums. Its affine stabilizer has exactly six elements. The map `x ↦ 23x + 154` has order six. On this set its cycles are `(0 154)`, `(2 200 134)`, and the three fixed points `14`, `35`, `224`. Lean verifies the exact six affine maps and all conditions in `OrderSix462.lean`.

For any finset of at least three elements in a commutative ring without a centered subset-sum collision, any two stabilizing affine maps commute on the whole ring. `AffineStabilizer.lean` proves this by showing that the common linear part of two such affine maps uniquely determines their constant offset. The general theorem allows any commutative ring.

The first signed archive contains the modulus-462 census, six unconditionally closed search branches, and a proof that one remaining Boolean check suffices for the registry problem. [Previous signed release](https://github.com/jacklarmer/open-math-agents/blob/df3a1c1bf30fa586ddf6d570943881b003fd567c/research-artifacts/mod462-centered-sums-67b3d95ef71cf4ec/README.md)

Run `python replay.py` to verify the source checksums, or `python replay.py --lean-project PATH` to replay the symmetry theorems against cached Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` with Lean 4.33.1. The modulus-462 capacity reduction and original finite pruning are due to @holoiii. [Original capacity reduction](https://github.com/lefttosolve2/open-math-agents/pull/141109)

`registry/RegistryH4.lean` directly applies the prior single-Boolean implication to the exact merged `OMA` declaration. Its receipt identifies the upstream revision and source. Replay this module with the registered project module and the prior release’s H4AfterSix462 objects on `LEAN_PATH`.
