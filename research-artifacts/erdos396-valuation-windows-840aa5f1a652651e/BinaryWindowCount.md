# How often does the binary valuation obstruct an Erdős 396 window?

Let $m=k+1\ge1$, let $s(n)$ be the number of ones in the binary expansion of $n$, and let $E_m(b)$ count integers $m\le n<2^b$ such that $v_2(n(n-1)\cdots(n-m+1))>v_2\binom{2n}{n}$. For each fixed $m$ there is an explicit constant $c_m>0$ with

$$E_m(b)\sim c_m\varphi^b,\qquad \varphi=(1+\sqrt 5)/2.$$

Thus the binary test rejects a proportion asymptotic to $c_m(\varphi/2)^b$ of a dyadic range. At window length $m=19$, it rejects 860,563,964 endpoints below $2^{30}$ and 110,164,224,232,451,185 below $2^{64}$. The smallest positive endpoint that satisfies the binary inequality for this length is $2^{16}-1$. The other prime valuations impose additional conditions on a common endpoint.

## Exact formula

Write $e=\lceil\log_2 m\rceil$, $D=2^e$, and $L=b-e$. If $b<e$, the range is empty. Otherwise the following formula holds for every $L\ge0$. Binomial coefficients are zero unless $0\le v\le u$ in $\binom uv$. Use $F_0=0,F_1=1$.

For $m\le r<D$, put $T_r=m-2s(r)+s(r-m)$. The contribution of endpoints $n\equiv r\pmod D$ is $\sum_{0\le j<T_r}\binom Lj$.

For $0\le r<m$, put $C_r=m-1-2s(r)+s(D+r-m)$ and $h=C_r-2$. If $L+h+1<0$, the contribution is zero. Otherwise it is

$$F_{L+h+2}-1+\sum_{j=0}^{h}\left[\binom L{j+1}-\binom{L+h-j}{j+1}\right].$$

An upper limit below zero gives an empty sum. Summing over all $r$ gives $E_m(b)$. Consequently

$$c_m=\frac1{\sqrt5}\sum_{0\le r<m}\varphi^{C_r-e}.$$

The error in the leading asymptotic consists of a bounded number of polynomials in $b$ of bounded degree for fixed $m$, together with exponentially small terms from Binet's formula. For $m=19$, the sum of the nineteen Fibonacci terms simplifies to $2995F_b+4846F_{b+1}$. Its leading constant is $(2995+4846\varphi)/\sqrt5$. The correction starts with $-b^{18}/18!$. To see this, for $C_r\ge3$ the correction removes the strong Schreier sets of minimum at most $C_r-1$ from $[1,L+C_r-1]$ (a strong Schreier set has size strictly less than its minimum). Its highest degree is $C_r-3$, with leading coefficient $-1/(C_r-3)!$ when $C_r\ge4$. The unique maximal $C_r$ equals 21, and every unwrapped cutoff $T_r$ is at most 17.

For $m=1$, the exact count simplifies to $F_b-1$ for $b\ge1$. This instance is classical. The positive exceptional endpoints are precisely four times the sequence in [OEIS A371176](https://oeis.org/A371176), whose binary support forms a Schreier set after shifting the bit positions. More generally, the summation over wrapped rows uses a shifted minimum-versus-cardinality condition on binary support. Andrews introduced the corresponding shifted families in 1974. The arithmetic step here identifies the separate shifts required for each residue of a falling-factorial window. [George E. Andrews, *Combinatorial Analysis and Fibonacci Numbers*](https://www.fq.math.ca/Scanned/12-2/andrews.pdf) · [Hùng Việt Chu, *The Fibonacci Sequence and Schreier–Zeckendorf Sets*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Chu2/chu9.html)

## Proof

Legendre's formula gives $v_2(n!)=n-s(n)$ and $v_2\binom{2n}{n}=s(n)$. Our failure condition is therefore $2s(n)<m+s(n-m)$. Write $n=Dq+r$. If $r\ge m$, the failure condition becomes $s(q)<T_r$. There are $\binom Lj$ choices of $0\le q<2^L$ with $s(q)=j$.

If $r<m$ we must have $q\ge1$. As $s(q-1)=s(q)-1+v_2(q)$, the condition becomes $s(q)<v_2(q)+C_r$. Write $q=2^t(2u+1)$. Then $0\le t<L$, $u<2^{L-t-1}$, and $s(u)\le t+h$. For a fixed digit sum $j=s(u)$ the number of choices, summed over $t\ge\max(0,j-h)$, is $\binom{L-\max(0,j-h)}{j+1}$ by the hockey-stick identity. Extending the resulting diagonal via $\sum_{i\ge0}\binom{a-i}{i}=F_{a+1}$ and correcting the terms $j\le h$ gives the displayed formula. Equivalently, translate each occupied bit position of $q$ upward by $C_r$. The resulting nonempty set has minimum strictly greater than its cardinality and its positions lie in $[C_r,L+C_r-1]$. This gives the independent strong-Schreier count used above. For large $b$, all the binomial corrections and all the $r\ge m$ terms are polynomials. Binet's formula gives the constant.

The smallest endpoint assertion follows from $m!\mid n(n-1)\cdots(n-m+1)$ and $v_2(m!)=m-s(m)$. A number with at least $m-s(m)$ set bits is at least $2^{m-s(m)}-1$. At that Mersenne endpoint $s(n-m)=s(n)-s(m)$ when $n\ge m$, giving equality in the binary test.

## Verification and context

The accompanying `binary_count.py` computes the closed form and tests it against a rolling sum of the individual factor valuations for all $1\le m\le45$ and $0\le b\le17$ (810 comparisons). This is a classical counting argument and an executable cross-check. The registered existence question requires all prime valuations at a common endpoint. The board's #879501 gives the elementary binary population-count threshold and #577559 locates possible binary governor deficits at individual rows. Dehorty's search and its certificates are available at [the public repository](https://github.com/jdehorty/erdos396).
