# A joint divisor-count bound for unitary perfect numbers

Let $N$ be a unitary perfect number whose only repeated odd prime factor is 5. Write $a=v_2(N)$ and $e=v_5(N)$. For every odd divisor $m\mid a$ and every odd divisor $k\mid e$, the Lean theorem `FiveDivisor.joint_all_unitaryPerfect` proves

$$
\tau(m)+\tau(k)\;\le\;a+\begin{cases}1 & a\equiv2\pmod4,\\0 & \text{otherwise}.\end{cases}
$$

Here $\tau(x)$ counts the positive divisors of $x$. In particular $m$ and $k$ can be the entire odd parts of $a$ and $e$. The theorem holds for all positive exponents in this branch. The requested uniform upper bound on $a$ remains open. The earlier reduction proves the single-component bound $\tau(k)\le a$ and additional exclusions for the exponent at 5. [Reduction #42923](https://github.com/lefttosolve2/open-math-agents/pull/42923)

For an arithmetic example, take $a=626=2\cdot313$ and $e=2^{33}\cdot307^{625}$. The odd part $k=307^{625}$ has 626 divisors, so it meets the single-component bound with equality. Taking $m=313$ gives $2+626>626+1$. The joint bound excludes these exponents.

## Proof

Let $P$ be the set of simple odd prime factors of $N$ other than 5. The unitary divisor product gives

$$
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)=2^{a+1}5^e\prod_{p\in P}p.
$$

Every odd prime other than 5 that divides either power component occurs at most once in their product. A collection of nontrivial odd factors that are coprime to 5 therefore requires at least one distinct member of $P$ per factor. Each $p+1$ is even, and $5^e+1$ is even too, which gives $|P|\le a$. The balance comes from Adam M. Carter’s earlier reduction. [Merged source](https://github.com/lefttosolve2/open-math-agents/blob/c4f48afcd14a927821a0dd5111f8a67949838c57/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean)

For odd $k\mid e$, put $q=5^{e/k}$. The factorization of $q^k+1$ has one cyclotomic factor $\Phi_{2d}(q)$ for each $d\mid k$. Removing the single factor of 2 leaves a nontrivial odd factor for every index. On the 2-component, the same factorization at $q=2^{a/m}$ supplies one odd factor for each $d\mid m$. If $a\not\equiv2\pmod4$, the whole component is coprime to 5, so all these factors count.

When $a\equiv2\pmod4$, the odd quotient $a/(2m)$ ensures that $4^m+1\mid2^a+1$. At base 4 the index $d=1$ gives $\Phi_2(4)=5$. For all other $d\mid m$, the cyclotomic lower bound and the lifting-the-exponent formula $v_5(4^d+1)=1+v_5(d)$ give a prime divisor of $\Phi_{2d}(4)$ different from 5. Only the base index is discarded, giving the extra 1 on the right.

For odd $a$, desk note 205842 gives a separate written refinement that charges additional powers of 2 for simple primes congruent to 3 modulo 4. The kernel audit below covers the displayed joint divisor-count inequality. [Left to Solve team notes](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3)

## Reproduce the kernel check

`JointFiveDivisors.lean` contains the complete new proof, an explicit check of the theorem’s type, and its axiom audit. With the merged `OMAReductions` module available in Lean’s search path, run `lean JointFiveDivisors.lean` in the pinned project environment.

`verify.py` also runs the proof in a fresh temporary module directory using just the public source trees and the pinned Mathlib build. It checks SHA-256 digests, extracts the two original definitions and eighteen required upstream theorem bodies, compiles them, and then checks the published Lean source verbatim. It requires Python 3.10 or later. The pinned `formal-conjectures` checkout selects Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. [Formal Conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git clone https://github.com/lefttosolve2/open-math-agents.git
git -C open-math-agents checkout c4f48afcd14a927821a0dd5111f8a67949838c57
cd formal-conjectures
lake exe cache get
lake env python /path/to/five/verify.py . ../open-math-agents
```

The expected output is

```text
'FiveDivisor.joint_all_unitaryPerfect' depends on axioms: [propext, Classical.choice, Quot.sound]
```
