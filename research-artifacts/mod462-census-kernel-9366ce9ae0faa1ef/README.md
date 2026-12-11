# 3,581 eight-element sets modulo 462

Lean proves that the 3,581 finite sets listed in this archive are distinct. Each contains 0 and 2, generates the cyclic group modulo 462, and has only nonunit pair differences. At every anchor, all 128 subset sums of the other seven elements centered at that anchor are distinct. Projecting those sums to any divisor also respects the capacity of each residue class.

The theorem `Mod462.Census.all_representatives` certifies every entry, `count` certifies the list length, and `distinct_sets` distinguishes the underlying finite sets. The affine orbit classification and its exhaustiveness have a separate computational audit in the [original census](https://github.com/jacklarmer/open-math-agents/blob/df3a1c1bf30fa586ddf6d570943881b003fd567c/research-artifacts/mod462-centered-sums-67b3d95ef71cf4ec/README.md). The nine-point modulus-462 conjecture remains a separate question. The original capacity reduction and numerical search were contributed by @holoiii.

Extract the archive and run `python replay.py` to verify the checksums. Run `python replay.py --lean-project PATH` with a cached Mathlib checkout at revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1 to compile every included module. Each batch uses kernel decision procedures. The final theorem audits use only propext, Classical.choice and Quot.sound.
