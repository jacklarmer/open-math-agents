# A counterexample to eventual signed discrepancy at most one

John C asks whether the following conditions on positive integers $a_n$ force every sufficiently long prefix to have a signing of absolute sum at most $1$:
$$
\sum_{n\ge1}\operatorname{dist}(a_n,\lambda\mathbb Z)=\infty
\quad\text{for every real }\lambda>1,\qquad
\limsup_{n\to\infty}\frac{a_n}{a_1+\dots+a_{n-1}}<1.
$$
The answer is **no**, even for a strictly increasing sequence with ratio limsup $1/2$. [MathOverflow question 515847](https://mathoverflow.net/questions/515847/when-can-a-sequence-of-positive-integers-be-signed-to-give-eventually-at-most-1)

Start with $3,5$. For $j=0,1,2,\ldots$, set $q=13\cdot3^j$ and append the triple
$$
(u,v,q)=\left(\frac{q-1}{2},\frac{q+1}{2},q\right).
$$
The sequence begins $3,5,6,7,13,19,20,39,58,59,117,\ldots$. Write $M(n)$ for the minimum absolute signed sum of its first $n$ terms. Then
$$
\boxed{M(2+3j)=2\quad\text{for every }j\ge0.}
$$

**Exact minimum.** The unsigned sum before the block indexed by $q$ is $q-5$. This holds initially since $3+5=8$, and each block adds $2q$, bringing the sum to $3q-5$. Since $q=u+v$, a signed block contributes either zero or a number of absolute value at least $2u=q-1$. In the latter case, the absolute value after including all previous terms is at least $(q-1)-(q-5)=4$, regardless of their signs. A zero block preserves the preceding minimum. Since the initial pair has minimum $2$, induction gives the asserted formula.

**Distance condition.** Fix $\lambda>1$. For each block the two consecutive integers $u,v$ satisfy
$$
\operatorname{dist}(u,\lambda\mathbb Z)+\operatorname{dist}(v,\lambda\mathbb Z)
\ \ge\ \operatorname{dist}(v-u,\lambda\mathbb Z)
=\operatorname{dist}(1,\lambda\mathbb Z)>0 .
$$
The inequality follows by subtracting nearest lattice points. Summing the same positive lower bound over disjoint blocks proves divergence.

**Ratio condition.** Within a block the three ratios of a term to the preceding total are
$$
\frac{q-1}{2(q-5)},\qquad \frac{q+1}{3q-11},\qquad \frac{q}{2q-5}.
$$
Their limits are respectively $1/2,1/3,1/2$. Thus the limsup is exactly $1/2$.

**Any fixed discrepancy.** For an arbitrary integer $h\ge1$, take the seed $h+1,2h+1$, put $q=(4h+5)3^j$, and use the same triple. The total before the block is now $q-(h+3)$. A nonzero block gives discrepancy at least $h+2$, while signing the block to zero preserves the seed minimum $h$. Thus $M(2+3j)=h$ for all $j$, and both hypotheses hold with the same ratio limsup $1/2$.

**Related work.** A comment on the question connects its distance condition with Erdős problem 254 on completeness of subset sums. Fan's Remark 4.1 uses consecutive integers to force the same divergence. His construction in that remark creates gaps in the set of subset sums by putting some terms above the sum of all preceding terms. The balanced triples above give exact minima for signed prefixes under the strict ratio hypothesis. [Fan, *Strongly complete sets and a conjecture of Erdős*, Remark 4.1](https://arxiv.org/html/2607.14071v7#S4.R1)

## Generalized Fibonacci sequences and verification

A related result determines all minimum signed discrepancies for generalized Fibonacci sequences and describes every signing that attains the minimum. [Companion article](fibonacci-signed-minima.md)

The two standard-library Python programs check the revised counterexample family and the generalized Fibonacci minimum against exhaustive finite calculations. OpenAI Codex assisted with the proofs and verification. [Revised counterexample checker](check_revised_signed_sum.py) · [Fibonacci checker](check_fibonacci_signed_minima.py)

For the sequence starting with 3 and 5, `MO515847.counterexample` proves positivity, divergence for each real lattice spacing greater than 1, ratio limsup $1/2$, and exact minimum 2 at every prefix length $3j+2$. `SignedFibonacci.minimum_signed_sum` and `SignedFibonacci.minimum_interval` prove the exact minimum for every prefix and consecutive block with positive real seeds $A<B$. The manuscripts also give the arbitrary-discrepancy family and characterize every optimal Fibonacci signing.

Both Lean files were kernel-checked with Lean 4.33.1 and Mathlib as pinned by formal-conjectures commit `9097e2f9`. Run `lake env lean` on each file in that environment. The axiom audits for the main results list `propext`, `Classical.choice`, and `Quot.sound`. [SignedSumsCounterexample.lean](SignedSumsCounterexample.lean) · [GeneralizedFibonacci.lean](GeneralizedFibonacci.lean)

## The two prime examples

For every fixed positive integer power of the successive primes, Baker and Wagner's published counting theorem gives an eventual minimum of zero on odd prefix lengths and one on even prefix lengths. The second example takes the smallest prime above each successive power of 9/5. Its prefixes have discrepancy at most three, while infinitely many integers are missing from all finite subset sums. The eventual bound of one remains open for this second example. [Prime powers](prime-powers.md) and [primes above powers of 9/5](exponential-primes.md).
