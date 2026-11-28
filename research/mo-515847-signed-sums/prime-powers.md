# Signed sums of fixed powers of the primes

Let $k\ge1$ be a fixed integer, let $p_j$ be the $j$-th prime, and put $a_j=p_j^k$ and $S_n=\sum_{j\le n} a_j$. The prime-power example in John C's question satisfies both hypotheses and has the exact eventual minimum

$$
\min_{\varepsilon_j\in\{-1,1\}}\left|\sum_{j\le n}\varepsilon_j p_j^k\right|
=
\begin{cases}
0 & n\ {\rm odd},\\
1 & n\ {\rm even}.
\end{cases}
$$

The conclusion follows from a 2016 theorem of Liam Baker and Stephan Wagner. Their formula also counts the signings that attain any fixed compatible target. [MathOverflow question](https://mathoverflow.net/questions/515847/when-can-a-sequence-of-positive-integers-be-signed-to-give-eventually-at-most-1) · [Baker and Wagner, §1.2 and equation (4)](https://publi.math.unideb.hu/paper/2117/download/)

## Signed sums

Fix $b\in\mathbb Z$ and let $R_n(b)$ be the number of signings with sum $b$. Baker and Wagner's equation (4), in the proof of Corollary 1, gives the following asymptotic along **all** $n$ with $b\equiv S_n\pmod 2$:

$$
R_n(b)\sim \frac{2^{n+1}}{\sqrt{2\pi\sum_{j\le n}p_j^{2k}}}.
$$

Their §1.2, example (3), applies to $a_j=f(p_j)$ for an integer-valued polynomial satisfying the stated arithmetic condition. For $f(x)=x^k$ this condition is $\gcd\{m^{k+1}:m\in\mathbb Z\}=1$, witnessed by $m=1$. On the opposite parity $R_n(b)=0$, because every signed sum is congruent to $S_n$ modulo two. The main term tends to infinity since $p_n\sim n\log n$. Take $b=0$ and $b=1$ and use the larger of their two thresholds. There are $n-1$ odd terms in the prefix, so $S_n\equiv n-1\pmod 2$. This gives the displayed exact minimum. [Baker and Wagner, pp. 471–472](https://publi.math.unideb.hu/paper/2117/download/) · [Roth and Szekeres, original partition theorem](https://doi.org/10.1093/qmath/5.1.241)

## The two hypotheses

For each fixed $r>0$, the prime number theorem and summation give $\sum_{j\le n}p_j^r\sim n^{r+1}(\log n)^r/(r+1)$. Consequently $a_n/S_{n-1}\sim(k+1)/n$.

For $\lambda>1$, write $\|t\|=\min_{m\in\mathbb Z}|t-m|$. The distance of $p_j^k$ to $\lambda\mathbb Z$ is $\lambda\|p_j^k/\lambda\|$. For irrational $\lambda$, uniform distribution of $p_j^k/\lambda$ modulo one gives a mean distance of $\lambda\int_0^1\|t\|\,dt=\lambda/4$. For rational $\lambda=u/v$ in lowest terms, every prime $p_j\nmid u$ satisfies $\|v p_j^k/u\|\ge 1/u$. In this case the individual distances are at least $1/v$ apart from finitely many exceptions. Thus the distance series diverges for every real $\lambda>1$. One can also deduce divergence for all $\lambda$ directly from condition C3 in Baker and Wagner. [Nair, Theorem 4, p. 64](https://bibliotekanauki.pl/articles/1391933.pdf) · [Baker and Wagner, §1.2](https://publi.math.unideb.hu/paper/2117/download/)

## A subset-sum proof

There is also an elementary deduction of the signed minimum once ordinary completeness of the prime powers is known. Here *complete* means that every integer at least some $C\ge1$ is a finite sum of distinct indexed terms. Completeness of $\{p^k\}$ follows, for example, from Fergusson's Theorem 4.16 with cutoff zero and $P(x)=x^k$. Its arithmetic hypothesis holds by taking $x=1$ at every prime. [Fergusson, *Partitions into Large Unequal Parts*, pp. 77–78](https://digital.library.adelaide.edu.au/server/api/core/bitstreams/4d93c430-8804-4558-9c5d-1ff6ccec1a0a/content)

Alternatively, the prime number theorem gives $\#\{p:x<p^k\le2x\}\sim k(2^{1/k}-1)x^{1/k}/\log x$. This exceeds five eventually. Combined with the divergence proved above, Fan's criterion shows that the prime powers remain complete after deleting any finite set. [Fan, Corollary 1.3](https://arxiv.org/html/2607.14071v7)

Suppose more generally that $a_1<a_2<\cdots$ is a complete sequence of positive integers with $\limsup a_{n+1}/a_n<2$. Write $P_n$ for the subset sums of its first $n$ terms. Then $[C,S_n-C]\cap\mathbb Z\subseteq P_n$ for all sufficiently large $n$. Jesse Geneson's Theorem 2 proves the same conclusion under the more general condition $S_n-a_{n+1}\to\infty$, allowing repeated terms. The following short proof uses the stronger ratio assumption. [Geneson, Theorem 2](https://arxiv.org/html/2609.25107v1#S2.ThmT2)

Choose $1<q<2$ with $a_{i+1}\le q a_i$ eventually. For $n$ large let $x=a_{n+1}$ and take $j$ maximal with $a_j\le x-C$. Then $j\le n$ and $a_j>(x-C)/q$. All integers in $[C,x-1]$ belong to $P_n$, because any representation of such a number uses terms less than $x$. Likewise $[C,a_j-1]\subseteq P_{j-1}$. Adjoining $a_j$ gives $[a_j+C,2a_j-1]\subseteq P_n$. These intervals touch or overlap, and $2a_j-C\ge x$ for large $n$ since $q<2$. Thus $P_n$ contains an interval starting at $C$ of at least $x$ consecutive integers.

Fix one such $n$. Adjoining $a_{n+1}=x$ extends this interval by $x$ integers. Its new cardinality is at least $2x\ge a_{n+2}$, so the extension repeats at every subsequent step. Hence for a fixed integer $D$ and all $m\ge n$, $P_m$ contains $[C,S_m-D]$. Complementing subsets also gives $[D,S_m-C]$, and the two intervals overlap for large $m$. This proves the central interval assertion and, by choosing $\lfloor S_m/2\rfloor$, the claimed parity minimum. In the prime-power case $a_{n+1}/a_n\to1$ by the prime number theorem.

In fact, eventual $a_{n+1}\le2a_n$ suffices. The integers $E_n=S_n-2a_n$ then increase weakly. If $E_n\to\infty$, Geneson's theorem applies because $S_n-a_{n+1}\ge E_n$. Otherwise $E_n$ is eventually constant and $a_{n+1}=2a_n$ eventually. In the latter case $S_n/2<a_{n+1}$ eventually. For $t\in[C,S_n-C]$ the smaller of $t,S_n-t$ is globally representable and too small to use any term after the prefix. Complementing that representation if necessary gives $t$ itself.
