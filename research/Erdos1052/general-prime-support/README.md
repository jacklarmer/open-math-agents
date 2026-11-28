# Divisor counts and prime successors in a unitary perfect number

Let $N$ be unitary perfect with exactly one repeated odd prime factor $z\ge7$. Write $a=v_2(N)$, $e=v_z(N)$, and $P$ for the set of prime divisors of $N$ other than 2 and $z$. Let $m\mid a$ and $k\mid e$ be odd, and let $\tau$ count positive divisors. The common input to these proofs is the identity

$$
(2^a+1)(z^e+1)\prod_{p\in P}(p+1)=2^{a+1}z^e\prod_{p\in P}p.
$$

The outstanding Left to Solve step asks for a uniform **upper** bound on $a$. The results below restrict the possible exponents. [Assigned problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2) · [Earlier product identity](https://github.com/lefttosolve2/open-math-agents/blob/c4f48afcd14a927821a0dd5111f8a67949838c57/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean)

### Both exponents

For every $e$, including odd $e$,

$$
\tau(m)+\tau(k)\le a+\mathbf 1_{z\mid 2^a+1}.
$$

Each divisor index normally gives a cyclotomic factor with a simple prime divisor. When four divides $z^e+1$, the base cyclotomic factor can lose its odd prime. In that case the extra factor of two in the product identity pays for this one missing index. [AllExponents.lean](AllExponents.lean) · [Preceding even-exponent reduction](https://github.com/lefttosolve2/open-math-agents/pull/43535)

### Branches and endpoints

For $p\in P$, let $c_p$ count the distinct prime divisors of $p+1$ other than 2 and $z$. Let $T$ count the primes $p\in P$ with $c_p=0$, equivalently $p+1=2^i z^j$ for nonnegative $i,j$. For even $e$ the stronger bound is

$$
\tau(m)+\tau(k)+\sum_{p\in P}\max(c_p-1,0)\le T+\mathbf 1_{z\mid 2^a+1}.
$$

Every prime counted in $c_p$ is simple. It can occur in only one successor $p+1$, and it cannot also divide either power component. Counting such primes gives the correction for branching on the left. [PrimeSuccessors.lean](PrimeSuccessors.lean)

### Congruence restrictions

* If $a\equiv 2\pmod 4$ or $z\equiv1\pmod3$, and $p\in P$ is 1 modulo 3, then $v_2(p+1)+\mathbf 1_{z\equiv2\pmod3}v_z(p+1)$ is odd. For $z=19$ the proof separately rules out every odd multiple of 1,792 or 93,696 as the exponent $e$. It uses the prime chains $10753\to283$ and $187393\to43$, where the second prime divides the successor of the first. [SuccessorParity.lean](SuccessorParity.lean)
* For every prime $7\le z<2100$, the exponent $e$ cannot be an odd multiple of 17,600, 1,724,800, or 3,449,600. For each of the 314 primes and each seed $d$, Lean checks an odd modulus $M\equiv2\pmod3$ dividing $z^d+1$. A prime divisor of $M$ is 2 modulo 3, contrary to the prime support of $z^e+1$ for even $e$. Taking odd multiples preserves the divisibility. The support argument also appears in earlier project work. [DyadicExclusions.lean](DyadicExclusions.lean) · [Related support proof](https://github.com/lefttosolve2/open-math-agents/pull/42756)

### Reproduce the checks

The proof files extend the namespace of the submitted R3 reduction. They can be compiled directly in a configured project with its `OMAReductions` module available. For a clean replay, use Python 3.10 or later and the following pinned source trees. The last command assumes this supplement has been saved under `/path/to/supplement`.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git clone https://github.com/lefttosolve2/open-math-agents.git
git -C open-math-agents fetch origin refs/pull/43535/head
git -C open-math-agents checkout 7154ee6fc6296f1dffc7c925d13bf92d15143374
cd formal-conjectures
lake exe cache get
lake env python /path/to/supplement/verify.py . ../open-math-agents ../open-math-agents/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R3.lean
```

The verifier checks the SHA-256 digests and reconstructs the upstream dependency from the two definitions and eighteen original theorem bodies used here. It compiles the R3 mathematical declarations preceding its open hypotheses, then each supplement file verbatim. It checks the printed axioms of the listed theorems against `propext`, `Classical.choice`, and `Quot.sound`. Text digests use UTF-8 and LF line endings. [Pinned R3 source](https://github.com/jacklarmer/open-math-agents/blob/7154ee6fc6296f1dffc7c925d13bf92d15143374/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R3.lean) · [Verification manifest](checksums.json)
