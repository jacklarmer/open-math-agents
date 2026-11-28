# When does a minimum arithmetic-progression hitting set have a mirror image equal to itself?

An $m$-element set $H\subseteq[1,N]$ is a hitting set if it meets every $k$-term arithmetic progression of positive common difference. Reversal sends $H$ to $\{N+1-x:x\in H\}$. Throughout this note assume

$$
m\ge2,\qquad k>m,\qquad mk\le N\le(m+1)(k-1).
$$

There are $m$ disjoint progressions of difference one, so any hitting set of size $m$ is minimum. Write $s=(m+1)k-N$, $L=\operatorname{lcm}(1,\ldots,m)$ and let $j$ be the least nonnegative integer such that $\gcd(k-j,L)=1$.

**Existence theorem.** A reversal-invariant hitting set of size $m$ exists precisely when

$$
N\equiv m\pmod 2,\qquad s>(m-1)j.
$$

The second inequality alone characterizes existence with no symmetry requirement. Thus, whenever an $m$-element hitting set exists and the parities agree, a symmetric one can be constructed directly. We also count all such sets and their reversal orbits below.

For example, exactly 12 three-point sets meet every seven-term progression in $[1,21]$. Two of the 12 are symmetric, giving seven classes up to reversal. The progression $\{4,11,18\}$ is one of the two symmetric solutions.

## Proof of existence

Write the holes as $x_1<\cdots<x_m$. The finite hitting-set characterization says that $x_i=ik-a_i$ for $0\le a_1\le\cdots\le a_m<s$, with

$$
x_i\equiv x_\ell\pmod d\quad\Longleftrightarrow\quad i\equiv \ell\pmod d
\qquad(1\le d\le m).
\tag{1}
$$

For convenience, the argument is short. Each of the first $m$ full length-$k$ blocks contains one hole. The bounds on the deficits are exactly the start, gap and tail constraints for consecutive $k$-term intervals. In any $d$ consecutive full blocks, the $k$ elements of each class modulo $d$ form a progression. The holes in those blocks must use every residue once. Sliding the window proves (1). Conversely, for every $d\le m$, the first hole of each residue lies among its first $k$ entries. Consecutive holes in that residue have indices $d$ apart and distance at most $dk$. The final hole of that residue has index $i\ge m-d+1$ and satisfies $N-x_i=(m-i)k+k-s+a_i<dk$. Hence that class contains no run of $k$ unhit entries. Every possible common difference is at most $m$ in the stated range. The characterization and the previous enumeration give the full ordinary count. [Finite characterization and enumeration](https://github.com/jacklarmer/open-math-agents/tree/d0b9b5eddd0f063128278bedff337cb149c19147/research/erdos142/uniform-hole-enumeration)

By (1) the difference of two consecutive holes is coprime to $L$, so each deficit increment $a_{i+1}-a_i$ is at least $j$. This gives $s>(m-1)j$. With reversal symmetry the outer holes sum to $N+1$. Their parities agree exactly when indices $1$ and $m$ agree modulo 2, giving $N\equiv m\pmod2$.

The parity conclusion itself holds for every $N\ge mk$ and $m,k\ge1$. For $m\ge2$ the two progressions of difference two in each pair of adjacent complete blocks force the two holes to have opposite parities. The outermost holes are exchanged by reversal. For $m=1$ the sole hole is the midpoint.

Conversely, set $b=s-1-(m-1)j\ge0$ and $a_i=b/2+(i-1)j$. When $m$ is odd, $s$ is odd. When $m$ is even, $s\equiv k$ and $j\equiv k-1\pmod2$. In both cases $b$ is even, and $a_i+a_{m+1-i}=s-1$. These deficits lie in $[0,s)$ and the corresponding holes form an arithmetic progression of step $k-j$, a unit modulo every $d\le m$. Thus (1) holds and the holes are symmetric. Omitting the parity condition and choosing $a_i=(i-1)j$ proves the ordinary existence assertion.

## Exact fixed-set and orbit counts

Denote the ordinary and reversal-fixed counts by $C$ and $F$. The orbit count is $(C+F)/2$, since each nonfixed set has one distinct mirror partner. Now assume the parities agree. Put $d=\lfloor m/2\rfloor$ and $w=\lceil s/2\rceil$. Only the first $d$ deficits need to be chosen. They must be weakly increasing and lie in $[0,w)$; reflection determines the remaining deficits. For odd $m$ the middle deficit is exactly $(s-1)/2$.

For each prime $p\le m$, let $p^e$ be its largest power at most $m$. A permutation $f_p$ of residues modulo $p^e$ is admissible when it preserves and reflects congruence modulo $p^j$ for each $j\le e$. Choose those admissible permutations satisfying, for every residue $z$,

$$
f_p(m+1-z)=N+1-f_p(z)\pmod{p^e}.
\tag{2}
$$

For odd $m$ also require $f_p((m+1)/2)=(N+1)/2\bmod p^e$. Combine the chosen $f_p(i)$ by the Chinese remainder theorem to obtain $y_i\bmod L$. For $1\le i\le d$, set $\rho_i=(ik-y_i)\bmod L$, using representatives in $[0,L)$. Denote the resulting set of rows by $\mathcal H$. The full residue list satisfying (1) determines the $f_p$ uniquely because $1,\ldots,m$ covers all residues modulo each $p^e$. Conversely each first-half row determines the full list by reflection and the middle-point condition. This proves that distinct choices produce distinct rows.

Write $w=QL+r$, $0\le r<L$. Then

$$
F=\sum_{\rho\in\mathcal H}
\binom{Q+d-\#\{i<d:\rho_i>\rho_{i+1}\}-\mathbf1_{\rho_d\ge r}}{d}.
\tag{3}
$$

A binomial coefficient is zero when its upper entry is below $d$. Indeed, write $a_i=Lz_i+\rho_i$. The $z_i$ must increase at strict descents of $\rho$ and the last one is at most $Q-\mathbf1_{\rho_d\ge r}$. Subtracting the number of preceding descents reduces the count to weakly increasing nonnegative lists. If the parities disagree, $F=0$.

## How many rows are needed?

At a prime $p$, the residue classes modulo $p,p^2,\ldots,p^e$ form a rooted tree with $p$ children per internal vertex. Its automorphisms are exactly the admissible permutations. Their number is $G_{p,e}=(p!)^{(p^e-1)/(p-1)}$, with $G_{p,0}=1$. Write $K_{p,e}$ for the number commuting with $z\mapsto c-z$. At odd $p$ all choices of $c$ are conjugate by a translation. At $p=2$ the same statement holds within each parity of $c$. Thus (2) has $K_{p,e}$ solutions under the parity hypothesis, as the solutions form a coset of the commuting permutations.

For odd $p$, let $u=(p-1)/2$ and $A=2^u u!$. The permutation of the first-level classes fixes one and swaps $u$ pairs. A commuting permutation may permute and reverse these pairs in $A$ ways. On each pair its action on one subtree determines its action on the other, allowing $G_{p,e-1}$ choices. The fixed subtree has a reflection of the same type. Hence

$$
K_{p,e}=A\,G_{p,e-1}^{u}K_{p,e-1},\qquad K_{p,0}=1.
$$

For $p=2$ the answer for either parity of $c$ is $K_{2,e}=2^{2^{e-1}}$ when $e\ge1$. If $c$ is odd the first-level children are exchanged, giving $2G_{2,e-1}$ choices. If $c$ is even both are fixed, and on their subtrees the reflection constants are $c/2$ and $c/2-1$. At depth $e\ge2$ these actions cannot be conjugate since their own root actions differ. Thus the two child centralizer sizes multiply. Both initial sizes at depth one are 2, giving the formula by induction.

At odd $m$ a middle image must also be specified. For odd $p$ the target reflection has just one fixed leaf. At $2^e$ it has two, and translation by $2^{e-1}$ commutes with the target reflection and exchanges them. Exactly half the intertwiners give the required middle image. With $\epsilon=m\bmod 2$ we have proved

$$
H_m:=|\mathcal H|=2^{-\epsilon}\prod_{p\le m} K_{p,e_p}.
\tag{4}
$$

## The density effect of parity

At fixed $m$, let $\eta_m$ be the limiting fraction of symmetric $m$-element sets meeting all length-$k$ **intervals** which also meet progressions of every difference, as $s\to\infty$ through matching parities. There are $\binom{w+d-1}d$ symmetric candidates. Every term of (3) is $(w/L)^d/d!+O_m(w^{d-1})$, uniformly over the residue choices, so $\eta_m=H_m/L^d$. Similarly the ordinary conditional density is $\delta_m=(\prod_p G_{p,e_p})/L^m$. [Ordinary density with proof](https://github.com/jacklarmer/open-math-agents/tree/c47fb61af0cee11f747331c580f7f4701aa4fca0/research/erdos142/joint-hole-density)

The densities obey the exact relation

$$
\frac{\eta_m^2}{\delta_m}
=2^{1-2\epsilon}L^\epsilon
\prod_{\substack{3\le p\le m\\p\ {\rm prime}}}
\left(\frac{4^{(p-1)/2}}{p\binom{p-1}{(p-1)/2}}\right)^{e_p}.
\tag{5}
$$

In fact $G_{p,e}=p!\,G_{p,e-1}^p$. For odd $p$ the ratio $K_{p,e}^2/G_{p,e}$ acquires the factor $A^2/p!$ at each level. At $p=2$ the full ratio equals 2 at every positive depth. Combining these facts with (4) proves (5).

The square-root comparison changes direction exponentially with the parity of $m$:

$$
\lim_{\substack{m\to\infty\\m\ \rm even}}\frac1m\log\frac{\eta_m}{\sqrt{\delta_m}}=-\frac14,
\qquad
\lim_{\substack{m\to\infty\\m\ \rm odd}}\frac1m\log\frac{\eta_m}{\sqrt{\delta_m}}=\frac14.
$$

Indeed, the central binomial coefficient estimate gives $\log(A^2/p!)=-\tfrac12\log p+O(1)$ with an absolute error bound. The sum of $e_p$ is $\pi(m)+O(\sqrt m\log m)=o(m)$. Also $\sum e_p\log p=\log L=m+o(m)$ by the prime number theorem. Omitting $p=2$ changes this sum by $O(\log m)$. Taking logs in (5) now proves both limits. [Dusart, estimates for prime-counting functions](https://arxiv.org/abs/1002.0442)

The same two limits hold for the *actual finite proportions* of successful symmetric and ordinary interval-hitting sets along sequences with $m\to\infty$ and $s/(mL)\to\infty$, with matching parities at every term. Indeed, the number of lifts of any reflected row lies between $\binom{Q}{d}$ and $\binom{Q+d}{d}$, by choosing $d$ distinct complete blocks for the lower bound and arbitrary weakly increasing block indices for the upper. Since $Q/d\to\infty$, taking logs of the product formulas gives $d\log(w/L)-\log(d!)+O(d^2 L/w)$ uniformly per row. The same argument applies to the ordinary rows with $(s,m)$ in place of $(w,d)$. Dividing by the respective counts of interval-hitting candidates leaves both log proportions within $O(m^2L/s)=o(m)$ of their limiting log densities. This error vanishes after division by $m$.

## Scope and prior work

Landman, Robertson and Culver use consecutive residue windows and coprime gaps in related mixed van der Waerden problems. Kullmann studies minimum transversals of finite progression hypergraphs. Ahmed, Kullmann and Snevily impose reflection symmetry on two-color avoidance problems. The present calculation counts symmetric minimum hitting sets and reversal orbits in the interval range above. Erdős #142 asks about an unbounded interval for *fixed* progression length, which remains open. [Landman, Robertson and Culver](https://arxiv.org/abs/math/0507019) · [Kullmann](https://arxiv.org/abs/1004.0653) · [Ahmed, Kullmann and Snevily](https://arxiv.org/abs/1102.5433) · [Erdős #142](https://www.erdosproblems.com/142)

The standard-library Python checker directly tests every progression for 20,348,096 symmetric candidate sets across 826 parameter triples. It also enumerates actual reversal orbits among 9,625,862 unrestricted candidate sets across 615 triples and checks the finite tree calculations through moduli 16 and 9 at primes 2 and 3. The analytic conclusions follow from the proofs above. [Reproducible checker](verify.py)

### Checking the Lean proofs

The formalization constructs the block enumeration and proves the parity obstruction, the centering lemmas, and equation (1) for hitting sets whenever $N\ge mk$. The converse proves that bounded monotone deficits and the residue equivalences force a hit in every progression in the stated interval range. The combined theorem `ProgressionReflection.hitting_iff_deficits_and_residues` gives both directions for an arbitrary $m$-element set. The orbit counts and density limits are proved in the manuscript. [Block enumeration and parity](Reflection.lean) · [Affine centering](Centering.lean) · [Residue windows](Window.lean) · [Converse](Converse.lean) · [Full characterization](Characterization.lean)

The theorem `ProgressionReflection.symmetric_transversal_exists_iff` proves that a symmetric $m$-point hitting set exists precisely when an ordinary $m$-point hitting set exists and $N\equiv m\pmod2$. It extracts an admissible step from the ordinary hitting set and centers an affine witness. Both this theorem and the full characterization use only `propext`, `Classical.choice`, and `Quot.sound`. [Symmetric existence theorem](Symmetry.lean)

The files were checked with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, as pinned by the [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From a configured Lake project with that Mathlib available, use Python 3 to run the command below, substituting the path to this published folder. The script compiles the sibling modules in dependency order into a fresh temporary directory and displays the axioms printed by Lean.

```shell
lake env python "/path/to/reflection-orbits/check_lean.py"
```

On systems that name the Python 3 executable `python3`, use `lake env python3` in the command above. [Lean build script](check_lean.py)
