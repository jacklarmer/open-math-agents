# The prime 17 in the single-component case $3^{19}$

Write $a=v_2(n)$. Suppose $n$ is unitary perfect, $v_3(n)=19$, every other odd prime divisor occurs once, and $a\ge12$. Then **$17\mid n$**. The assigned step already gives $a\ge262$. This implication uses the original multiplicative equation and holds in each of the three surviving exponent classes.

The chain argument adapts the bottom-up method of S. W. Graham, *Unitary perfect numbers with squarefree odd part* (1989). Graham's theorem treats a squarefree odd part. Here the repeated prime gives further terminal primes $2^b3^c-1$, and its valuation bounds their number. [Original article](https://www.fq.math.ca/Scanned/27-5/graham.pdf)

## Removing the forced component

Let $P$ be the set of simple odd prime divisors other than 3. The exact balance is

$$
(2^a+1)(3^{19}+1)\prod_{p\in P}(p+1)=2^{a+1}3^{19}\prod_{p\in P}p.
$$

Every prime $q>3$ in the left side occurs exactly once on both sides. Factoring $3^{19}+1=4\cdot2851\cdot101917$ and following odd prime factors of shifts forces the following ten elements of $P$.

|Forced prime|Its source|
|---:|---|
|2851, 101917|$3^{19}+1$|
|23, 31|$2851+1=4\cdot23\cdot31$|
|131, 389|$101917+1=2\cdot131\cdot389$|
|11|$131+1=4\cdot3\cdot11$|
|5, 13|$389+1=2\cdot3\cdot5\cdot13$|
|7|$13+1=2\cdot7$|

Call this set $F$. Its ten sources above preclude another occurrence of any $q\in F$ in $p+1$ for $p\in S=P\setminus F$. Thus each prime divisor $q>3$ of such a $p+1$ belongs to $S$ and divides the shift of at most one $p$.

## Bounding the full prime support by its leaves

For every $p\in S$ for which some $q>3$ divides $p+1$, choose one such $q$ as its child. Every vertex has at most one chosen child and at most one parent. Since $2q\le p+1$, the resulting finite components are disjoint chains. Each terminates at a distinct prime $q=2^b3^c-1$, with $b\ge1$ and $c\ge0$. There are at most 19 leaves with $c>0$, since each spends at least one factor of 3 on the left side of the exact balance.

Let $A(q)=(q+1)/q$ and $B(q)=(q+1)/(q-1)$. For an ascending step to $r\ge2q-1$,

$$
A(q)B(r)\le B(q).
$$

Indeed, $B$ decreases and equality holds at $r=2q-1$. Also $A(q)\le B(q)$. Induction bounds the product of all factors $A$ on a chain by $B(q)$ at its leaf. If every possible immediate parent satisfies $r\ge tq-1$, the improved bound is $A(q)B(tq-1)$, including for a chain consisting only of its leaf.

Suppose $17\notin P$. The following are all possible leaf primes smaller than 4096 outside $F\cup\{2,3,17\}$, with valid multipliers $t$.

| $q$ | 47 | 53 | 71 | 107 | 127 | 191 | 383 | 431 | 647 | 863 | 971 | 1151 | 2591 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $t$ | 6 | 4 | 4 | 6 | 6 | 22 | 4 | 4 | 6 | 10 | 18 | 4 | 12 |

The list follows by testing $0\le b\le12,0\le c\le7$ in $2^b3^c-1$. These bounds cover every candidate below 4096. For each table entry, test $t'q-1$ for every positive even $t'<t$; all are composite. Every parent has this form with an even multiplier because $r+1$ is even and $q$ is odd. Denote by $D$ the product of the 13 factors $A(q)B(tq-1)$.

## The two tails

Each leaf $q\ge4096$ with $3\mid q+1$ costs at most $B(q)\le2048/2047$. There are at most 19 such leaves.

Every other large leaf is $2^b-1$ for $b\ge13$; each exponent occurs at most once. Its factor is bounded by $B(2^b-1)=1/(1-2^{1-b})$. For any finite set $T\subseteq\{13,14,\ldots\}$,

$$
\prod_{b\in T}(1-2^{1-b})\ \ge\ 1-\sum_{b\in T}2^{1-b}\ \ge\ 1-1/2048.
$$

Thus every possible large Mersenne leaf together costs at most one additional factor $2048/2047$. In particular

$$
\prod_{p\in S} A(p)\le D(2048/2047)^{20}<1.138252.
$$

But the forced factors and $a\ge12$ give the following strict rational inequality.

$$
\frac{4097}{4096}(1+3^{-19})\prod_{p\in F}A(p)\,D(2048/2047)^{20}<2.
$$

For checking the comparison, $(1+3^{-19})\prod_{p\in F} A(p)=2^{23}/3^{14}$ exactly and $D=\prod_{q\text{ in table}}(q+1)t/(tq-2)$. The exact balance divided by $n$ requires the left-hand product with the actual primes to be 2. Its first factor $1+2^{-a}$ is at most $4097/4096$, giving a contradiction.

Consequently $17\in P$. Its unique source is either $2^a+1$, which happens exactly when $a\equiv4\pmod8$, or $p+1$ for some other simple prime divisor $p\equiv-1\pmod{17}$. In the latter case $p\ge67$. This leaves the upper bound on $a$ open.
