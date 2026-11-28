# Signed sums and missing subset sums for the first primes above powers of 9/5

Let $r=9/5$, let $a_n$ be the smallest prime strictly larger than $r^n$, starting at $n=1$, and write $S_n=\sum_{j=1}^n a_j$. This is one of the examples in the revised signed-sum question. For this particular sequence we prove two bounds.

- Every prefix admits a signing of absolute sum at most **3**. At odd prefix lengths the bound is **2**.
- Infinitely many explicitly specified positive integers are missing from **all finite subset sums**. Taking $b_4=15$ and $b_{n+2}=b_n+a_{n+2}$ for even $n\ge4$ gives such integers. The first four are 15, 52, 165 and 524.

The second assertion rules out a route based on proving that every sufficiently large integer is a subset sum. Eventual signed discrepancy at most one and the distance condition for *every* real lattice spacing remain unresolved for this prime sequence. The general conjecture already has a counterexample using a different sequence. [Original source and examples](https://mathoverflow.net/questions/515847/when-can-a-sequence-of-positive-integers-be-signed-to-give-eventually-at-most-1) · [Counterexample to the general conjecture](https://github.com/jacklarmer/open-math-agents/tree/6f5c7dce0073812af4bb99b025d8c18b6f98e296/research/mo-515847-signed-sums)

## Explicit bounds for the primes

For all $n\ge4$,
$$
r^n<a_n\le\tfrac{11}{10}r^n.
$$
For $n=4,\ldots,21$ the primes are
$$
11,19,37,67,113,199,359,643,1163,2083,3761,6761,12149,21863,39359,70841,127487,229469.
$$
They can be checked by trial division. For $n\ge22$, $r^n>396738$, so Dusart's Proposition 6.8 gives a prime $\le r^n(1+1/[25(\log r^n)^2])<1.1r^n$. The sequence starts $2,5,7$ and is strictly increasing, since $1.1<r$. [Dusart, Proposition 6.8](https://arxiv.org/pdf/1002.0442#page=8)

## Every signed minimum is at most three

For $n\ge5$, summing $a_j>r^j$ gives
$$
S_{n-1}>(r^n-r)/(r-1)\ge1.1\,r^n\ge a_n.
$$
The cases $n=3,4$ satisfy $a_n\le S_{n-1}$ directly. The subset sums of $2,5$ are $0,2,5,7$, with maximum spacing 3. Suppose the subset sums of a prefix have maximum spacing at most 3 from 0 to their total $S$. On adjoining a term $a\le S$, the new sums are their union with their translate by $a$. The two ranges $[0,S]$ and $[a,S+a]$ overlap. In either range, the old or translated list fills the range with gaps at most 3, and the combined list has the same maximum-spacing bound. Induction proves the assertion for every prefix of length at least two.

Take the nearest subset sum to $S_n/2$ and assign opposite signs to the chosen and unchosen terms. The absolute discrepancy is at most 3. The one-term case is immediate. At odd $n$ the total is even, so the discrepancy is an even integer at most 2. Both bounds are sharp over the indicated prefix lengths. The length-two prefix $2,5$ has minimum 3 and the length-one prefix has minimum 2.

## Infinitely many integers have no subset-sum representation

For $n\ge4$ we have $S_{n-1}<\tfrac75r^n$. The base is $14<\tfrac75r^4$, and the induction uses $\tfrac75+\tfrac{11}{10}<\tfrac75r$. Also,
$$
\tfrac75 r^n\le b_n\le\tfrac85r^n\qquad(n\ge4\text{ even}).
$$
The bounds hold for $b_4=15$. Dividing $b_{n+2}=b_n+a_{n+2}$ by $r^{n+2}$ shows that the ratios stay in $[7/5,8/5]$, since $1+(7/5)/r^2>7/5$ and $11/10+(8/5)/r^2<8/5$.

It follows that $S_{n-1}<b_n<a_{n+1}$. Thus a representation of $b_n$ must use $a_n$ and only earlier terms in addition. No subset of $2,5,7,11$ sums to 15, since after taking 11 the remainder 4 cannot be made from $2,5,7$. For the induction step any representation of $b_{n+2}$ must include $a_{n+2}$, leaving $b_n$. This contradicts the induction hypothesis. The recurrence produces an unbounded sequence of globally missing integers. Geneson's prefix-sum theorem assumes global completeness, which therefore fails here. [Geneson, Theorem 2](https://arxiv.org/html/2609.25107v1#S2.Thm2)

## Which hypotheses of the signed-sum problem are known here?

The prime number theorem gives $a_n/r^n\to1$, hence $a_n/S_{n-1}\to r-1=4/5$. For rational $\lambda=u/v>1$ in lowest terms, $a_n$ is eventually coprime to $u$, so $\operatorname{dist}(a_n,\lambda\mathbb Z)\ge1/v$ eventually. The required series diverges.

For completeness, the number of exceptional real $\lambda>1$ is at most countable. Put $\theta=1/\lambda$ and let $R=\sup a_{n+1}/a_n<\infty$. If $\|a_n\theta\|\to0$, choose $\epsilon>0$ with $(1+R)\epsilon<1/2$. Once all errors are below $\epsilon$, each nearest integer $z_{n+1}$ to $\theta a_{n+1}$ is necessarily the nearest integer to $(a_{n+1}/a_n)z_n$. Thus an index $N$ and an integer $z_N$ determine all later $z_j$ and $\theta=\lim z_j/a_j$. There are countably many such initial data. Convergence of the series of distances implies this necessary condition. Countability arguments of this kind are used in the study of complete sequences. [Fan, Lemma 3.1](https://arxiv.org/html/2607.14071v7#S3.L1)

The accompanying Python file checks the finite primes and all rational inequalities used for the infinite induction. [Exact checker](check_exponential_primes.py)
