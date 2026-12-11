# All ninth-point extensions of the modulus-462 census

For every one of the 3,581 listed eight-element sets and every residue outside that set, adding the residue creates a centered subset-sum collision at an original point. This covers 1,625,774 extensions, including those with unit pair differences. For 3,579 sets a single center covers all 462 residues. The other two sets both have full coverage from the two centers 0 and 2 together. They are

- 0, 2, 9, 20, 42, 240, 336, 416
- 0, 2, 9, 174, 218, 240, 350, 450.

For each center a with original subset sums S, adding y creates a collision there precisely when y belongs to a + S - S. The program checks the masks by signed differences and independently recomputes selected masks from the positive subset sums. The covered residues include the original eight; the extension claim applies to the other 454.

Extract the archive and run `python replay.py` to verify the exact input and run both the unrestricted calculation and the earlier compatible-point calculation. The original capacity reduction and numerical pruning were contributed by @holoiii. [Lean verification of the original 3,581 eight-point sets](https://github.com/jacklarmer/open-math-agents/blob/63082df0efe22d0f581ca947333c4b334dc61161/research-artifacts/mod462-census-kernel-9366ce9ae0faa1ef/README.md).
