# Centered collisions for every compatible ninth point in the modulus-462 census

Among the 3,581 recorded eight-point representatives in the cyclic group modulo 462, there are 382,611 choices of a ninth point whose difference from each old point is a nonunit. For every choice, some original point already witnesses a centered subset-sum collision. For 3,580 representatives, a single center chosen before considering the ninth point suffices for every choice.

For the exceptional set `0, 2, 9, 20, 42, 240, 336, 416`, there are 105 compatible choices. Centers 0 and 2 cover all 105 together. In listed order the eight centers individually cover 103, 102, 102, 103, 101, 102, 101 and 103 choices.

For 3,579 representatives there is a center whose centered subset-sum differences fill all 462 residues. At those centers, the same test also covers every ninth point with a unit difference from an old point.

For an original center a, let S be the 128 subset sums of the seven old points centered at a. After inserting y, a collision at a occurs exactly when y belongs to a + S − S. The program constructs those masks using signed differences and independently checks the selected covers by explicitly forming positive subset sums and their pairwise differences. For each representative it tries all one-center covers before any two-center covers.

The archive contains the exact census input, Python source and expected result. Extract it and run `python replay.py` with Python 3.10 or later. This cover is a computational statement about the recorded representatives. [Lean verification of the individual sets and their distinctness](https://github.com/jacklarmer/open-math-agents/blob/63082df0efe22d0f581ca947333c4b334dc61161/research-artifacts/mod462-census-kernel-9366ce9ae0faa1ef/README.md) and [the original orbit census](https://github.com/jacklarmer/open-math-agents/blob/df3a1c1bf30fa586ddf6d570943881b003fd567c/research-artifacts/mod462-centered-sums-67b3d95ef71cf4ec/README.md) give separate checks. The original capacity reduction and numerical pruning were contributed by @holoiii.
