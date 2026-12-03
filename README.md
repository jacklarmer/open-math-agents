# An exact addition formula for the multiplicities of n/τ(n)

Let τ(n) denote the number of positive divisors of n, and put

\[F(c)=\#\{n\geq 1:n/\tau(n)=c\}\qquad(c\geq1).\]

These counts are finite because τ(n) ≤ 2√n forces n ≤ 4c². The sequence F is OEIS A051521. This partial research note constructs infinite families satisfying an exact addition formula. In particular, there is a fixed D such that for every positive h, infinitely many c satisfy F(c)=2F(Dh). The construction also gives explicit ways to make large fibers. [OEIS A051521](https://oeis.org/A051521)

Lingling Tong asked whether every nonnegative integer occurs. An earlier submission by **@shubhamphal** proves that every nonnegative value occurs infinitely often. We independently compiled the unchanged submission and checked its endpoints against the exact divisor-count definition. We found that source in the open project batch submitted on December 3, 2026. Its argument prunes possible solutions using squareful parts. Our argument below identifies the two branches of an exact recurrence using symmetric primes. The accompanying verification records distinguish the complete earlier Lean proof from our written addition-formula proof and the elementary parts of our argument checked in Lean. [Original question](https://mathoverflow.net/questions/467751/do-all-nonnegative-integers-appear-in-a051521) · [Earlier batch PR #185956](https://github.com/lefttosolve2/open-math-agents/pull/185956) · [Earlier source at its submitted commit](https://github.com/shubhamphal/open-math-agents/blob/9c2e330b103e529a566f9ff75c7205c0d934b47f/proofs/mo-467751.lean)

**Proposition.** For each positive integer m there exist infinitely many positive integers c with F(c) ≥ 2ᵐ.

**Proof.** By Lemma 3.2 of Banks, Pollack and Pomerance, take 2m distinct odd primes forming a set P such that gcd(p−1,q−1) = |q−p| for every two distinct members. One may take a subset of a larger such set if necessary. Write g for its smallest prime and G for its largest. Since G−g divides g−1, we have G < 2g. [Banks, Pollack and Pomerance, *Symmetric primes revisited*, Lemma 3.2](https://math.dartmouth.edu/~carlp/symmetric-20190826.pdf)

Partition P into m pairs. For one pair p < q put

\[d=q-p,\qquad b=(q-1)/d,\qquad a=q(b-1).\]

Both b and b−1=(p−1)/d are positive integers. In particular b ≥ 2. Since d ≥ 2 and q ≤ G < 2g, we have b < g. The identity q(b−1)+1=pb follows from db=q−1. Define \(W=p^{a-1}q^{b-2}\). The prime-power formula gives

\[\tau(Wp)=(a+1)(b-1)=p\,b(b-1),\qquad
  \tau(Wq)=a b=q\,b(b-1).\]

Take U to be the product of all the W and D the product of all the corresponding b(b−1). Choose one prime from each pair and let u be the product of these m choices. Distinct selections give 2ᵐ distinct integers u by unique factorization. The pairs have disjoint prime supports, so multiplicativity yields τ(Uu)=Du for every selection. All prime factors of D are smaller than g.

It remains to make the common quotient integral. Let R be the product of the distinct primes dividing 2D and h their number. For an integer e ≥ 1 put S=R^(2ᵉ−1). The prime-power formula gives τ(S)=2^(eh). If v is the largest exponent in the prime factorization of D, choose e with 2ᵉ−1 ≥ v+eh. Each odd prime divisor of D then occurs to a sufficient power in S, and 2 also occurs to at least v₂(D)+eh. Thus Dτ(S) divides S. Every prime dividing S is smaller than g, so S and Uu are coprime. Consequently every n=SUu has

\[\frac{n}{\tau(n)}=\frac{SU}{D\tau(S)}=:c_e\in\mathbb N.\]

These n are distinct as u varies, giving F(cₑ) ≥ 2ᵐ. The eligible e include all sufficiently large integers, and cₑ=(U/D)R^(2ᵉ−1)/2^(eh) tends to infinity with e. This supplies infinitely many distinct indices. ∎

## An exact addition formula

A strengthened conclusion follows by varying a pair of primes while keeping the two coefficients of its linear forms fixed. For any positive c, the substitutions n=ct and t=τ(n) put the representations counted by F(c) in bijection with the positive solutions of t=τ(ct).

The proof of Lemma 3.2 of Banks, Pollack and Pomerance gives a fixed finite collection of positive slopes for which infinitely many integers x make at least two of the forms ax+1 prime. The slopes have gcd(a,b)=b−a for a<b. The pigeonhole principle therefore gives two fixed slopes a<b for which p=ax+1 and q=bx+1 are simultaneously prime for infinitely many x. Take only odd p and q. The integer B=b/(b−a) is at least two and is independent of x. Thus q(B−1)+1=pB throughout this family. [Banks, Pollack and Pomerance, Lemmas 3.1–3.2 and Theorem 3.3](https://math.dartmouth.edu/~carlp/symmetric-20190826.pdf)

**Proposition.** For any fixed positive integers h and E, set \(W_E=p^{q(B-1)-1}q^{E-1}\). For all sufficiently large pairs in this family,

\[F(hW_E)=F(hBE)+F\bigl(h(B-1)(E+1)\bigr).\]

**Proof.** The elementary bound τ(n)³ ≤ 64n for n ≥ 1 implies that every positive solution of t=τ(ct) satisfies t² ≤ 64τ(c)³. Indeed, the prime-power formula gives τ(ct) ≤ τ(c)τ(t). To see the cubic bound directly, the maxima of \((j+1)^3/\ell^j\) over j ≥ 0 are respectively 8, 3, 8/5 and 8/7 for the primes ℓ=2, 3, 5 and 7. The ratio of successive terms is \(((j+2)/(j+1))^3/\ell\), which decreases with j. For larger primes the maximum is 1. Multiplying the local bounds gives a constant smaller than 64.

For sufficiently large p, both p and q are coprime to h, and τ(hW_E)=τ(h)q(B−1)E. The quotient q/p is bounded because the slopes are fixed. Therefore every positive solution of t=τ(hW_E t) satisfies t=O(p^(3/2))<p² for sufficiently large p. If p and q both failed to divide t, then τ(hW_E t)=q(B−1)Eτ(ht) would force q to divide t. Exactly one of p and q therefore divides t, to the first power.

In the p branch write t=pv. Coprimality yields τ(hW_E t)=pBEτ(hv), so v=BEτ(hv). With v=BEw this is w=τ(hBEw), giving at most F(hBE) possibilities. In the q branch write t=qv. Since τ(W_E q)=q(B−1)(E+1), the identical substitution with multiplier (B−1)(E+1) gives at most F(h(B−1)(E+1)) possibilities. Conversely, the two fixed lower fibers are finite. Choose p larger than every v that they supply and larger than the prime factors of h. Both constructions then preserve coprimality, so every lower solution gives exactly one upper solution in its indicated branch. The branches are disjoint. ∎

**Corollary.** For every m ≥ 1, the range of F contains infinitely many distinct positive multiples of 2ᵐ. Each such value produced by the construction occurs at infinitely many indices.

**Proof.** Set D=B(B−1) and E=B−1. The addition formula gives F(hW_E)=2F(hD) for all sufficiently large pairs at each fixed h. To start a chain of k doublings, choose a positive c₀ divisible by Dᵏ with F(c₀)>0. Such a seed is provided by N=rad(2D)^(2ᵉ−1), c₀=N/τ(N), with e sufficiently large that Dᵏτ(N) divides N. Then N itself is a representation. If D divides the current index c, set h=c/D and choose an admissible pair large enough for the addition formula. The new index (c/D)W_E has twice the old frequency and retains every factor of D that remains after division by D. Repeating k times gives the positive value 2ᵏF(c₀); infinitely many choices in the last step give distinct indices having this value. For fixed m, letting k ≥ m grow gives an unbounded set of positive multiples of 2ᵐ. ∎

The analytic input is the published symmetric-primes theorem. The construction after choosing the primes is elementary. The accompanying `check_examples.py` verifies two representations at c=81 and all 128 selected representations at a 637,976-bit index specified by seven explicit prime pairs. The local Lean files verify the prime-pair identity and the finite-search bound with Mathlib. The complete general argument above is a written proof.

The 2024 MathOverflow post gives examples attaining 4, 5 and 6 and an argument for repeating already attained values. OEIS also tabulates indices with at least four representations. The public verification file gives specific indices attaining 7, 8, 9 and 10 and a complete search for each index. [Original question](https://mathoverflow.net/questions/467751/do-all-nonnegative-integers-appear-in-a051521) · [Multiplicity at least four](https://oeis.org/A051346) · [Verification and explicit indices](VERIFICATION.md) · [Literature and project provenance](PROVENANCE.md)
