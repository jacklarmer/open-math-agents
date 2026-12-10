# Three outsiders modulo 390

Let $A$ be a nine-element subset of $\mathbb Z/390\mathbb Z$ containing $0$ and $3$. If exactly three members of $A$ lie outside the multiples of $3$, then $A$ has a centered subset-sum collision. More precisely, there is an $a\in A$ and there are distinct subsets $S,T\subseteq A\setminus\{a\}$ such that

$$\sum_{x\in S}(x-a)=\sum_{x\in T}(x-a)\pmod {390}.$$

The Lean endpoint is `Mod390.normalized_three_outside` in [ThreeOutsideClosed.lean](ThreeOutsideClosed.lean). Both membership assumptions and the count of three appear in its statement. The coordinate-free corollary applies to a nine-set if one residue class modulo three contains exactly six points and two of those six points have difference of gcd exactly $3$ with $390$. An affine change of coordinates sends that pair to $0,3$. The result gives an anchor and a divisor $d$ of $390$ for which more than $390/d$ centered subset sums land in one residue class modulo $d$. Taking $d=390$ suffices. The declarations `Mod390.collision_of_six_in_class` and `Mod390.overCapacity_of_six_in_class` state the two conclusions in [SixClassClosed.lean](SixClassClosed.lean).

## Proof

Dividing the six multiples of three by three gives a six-element subset $B$ of $\mathbb Z/130\mathbb Z$ containing $0$ and $1$. A collision in $B$ lifts to a collision in $A$. Suppose all centered subset sums at each anchor in $B$ are distinct. Write $D_a$ for the differences of two centered subset sums at $a\in B$.

The finite theorem `Mod130.Except.dichotomy` proves that either the union of the $D_a$ is the whole group, or all omitted residues belong to a single pair $\{d,-d\}$ and the union of the translates $2a+D_a$ is the whole group. The calculation visits increasing extensions of $\{0,1\}$. Each sector is checked by Lean's kernel, and the sectors are assembled in [ExceptionClosed.lean](ExceptionClosed.lean). [ExceptionDichotomy.lean](ExceptionDichotomy.lean) gives the mathematical statement.

Two of the three outsiders must belong to the same class modulo three. If $A$ has no collision, their difference in quotient coordinates must be missing from every $D_a$. The dichotomy therefore gives both the signed pair of possible missing differences and the shifted coverage. When the outsiders occupy both nonzero classes, the shifted coverage constructs a collision using two outsiders from different classes. When they occupy one class, the three quotient pairwise differences would all have to lie in $\{d,-d\}$ for a nonzero $d$. Their additive relation forces $d=0$ or $3d=0$, both impossible modulo 130. The two cases are combined in [ThreeOutside390.lean](ThreeOutside390.lean).

This proves a case of the [modulus-390 capacity question](https://lefttosolve.com/p/Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H2). The underlying reduction is due to @holoiii, and @ahengyuc suggested exploiting the quotient transfer. The affine-coordinate argument adapts the earlier proof for modulus 330. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/141109) · [Modulus-330 proof](https://github.com/jacklarmer/open-math-agents/blob/3d78218a7eb718b84749c55e53b8e3080a82ba90/Mod330OriginalH1.zip)

## Replay

Use Python 3.9 or newer and Lean 4.33.1. From a Lake project with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` and its compiled dependencies available, extract the archive and run the following command. Replace the path with the location of the extracted script.

```sh
lake env python /path/to/extracted/replay.py --jobs 2
```

The script verifies the member SHA-256 digests in `manifest.json`, builds every included Lean source in a fresh temporary directory, and prints the axiom reports for the finite computation, quotient dichotomy and modulus-390 conclusions. Set `--jobs 1` to run sequentially. The archive includes all local imports. Mathlib and its dependencies come from the specified Lake project.
