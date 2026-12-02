# An exceptional-set exponent for OEIS A347259

For a prime $P$, let $W(P)$ count primes $p$ such that $2p<P$ and $P-2p$ is a product of exactly two primes, counted with multiplicity. There exists $c>0$ such that

$$
\#\{P\le X:P\text{ prime},\ W(P)\le cP/(\log P)^2\}
\ll X^{187/200}(\log X)^{11}.
$$

We first prove the following intermediate bound for every $\eta>0$ and $\varepsilon>0$:

$$
\#\{P\le X:P\text{ prime},\ W(P)\le P^{1-\eta}\}
\ll_{\eta,\varepsilon} X^{187/200+\varepsilon}.
$$

Both estimates hold when only representations $P=2p+3q$ with $p,q$ prime are counted. Consequently, for every fixed $K$, the exceptional primes with $W(P)\le K$ satisfy $\sum P^{-s}<\infty$ for every real $s>187/200$. The result allows infinitely many prime exceptions and gives no finite cutoff for the excluded counts in A347259. [OEIS A347259](https://oeis.org/A347259)

## Proof using Hongze Li's major and minor arc estimates

Fix Li's sufficiently small interval parameter $\lambda>0$ and work on $(1-\lambda)N\le m\le N$. In his notation take $a_1=2$, $a_2=3$, $\theta=0.065=13/200$ and $Q=N^\theta$. For large $N$ these fixed coefficients meet $B^2\le Q$ with $B=\max(a_1,a_2)=3$. Equations (2.6), (2.8) and (2.9) decompose the weighted count as

$$
R(m)=R_1(m)+R_2(m)
=\sum_{\substack{2p+3q=m,\ p,q\ {\rm prime}\\
2p,\,3q\ \in\,(N^{1-\lambda},N]}}\log p\log q.
$$

For a given $p$, the equation determines $q=(m-2p)/3$. Each pair counted for prime $P$ gives one distinct witness in $W(P)$, including the case $q=3$. Thus $0\le R(P)\le W(P)(\log N)^2$. [Hongze Li, *A numerical bound for small prime solutions of some binary equations*, pp. 48–49](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf#page=1)

The major-arc lower estimate has **no discarded prime targets** on this interval for sufficiently large $N$. In §8 Li divides the argument into three cases. Case (i), with no exceptional character, gives $R_1(m)\gg N/(a_1a_2)$ by (8.1). In case (ii), the exceptional conductor $\widetilde r$ is coprime to $m$, and the proof through (8.5) and the following display gives $R_1(m)\gg \omega N/(a_1a_2)$, where $\omega=(1-\widetilde\beta)\log Q$ for the exceptional real zero. Lemma 5.1 with $Y=Q$ gives $\widetilde r\le Q$ and $1-\widetilde\beta\gg_v\widetilde r^{-v}$ for each fixed $v>0$. Since every prime $P$ on this interval exceeds $Q$ and is coprime to $6$, case (iii), which requires $(P,\widetilde r)>1$, cannot occur. In particular, for each fixed sufficiently small $v>0$,

$$
R_1(P)\gg_v NQ^{-v}
$$

uniformly for these prime targets. The dependence on $v$ can be ineffective through the exceptional-zero bound. [Li, Lemma 5.1, p. 52](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf#page=5) · [Li, §8, pp. 62–63](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf#page=15)

The Parseval estimate in §4, immediately before the last counting step of the proof of Lemma 2.1, is

$$
\sum_m |R_2(m)|^2\ll N^3(a_1a_2)^{-1}Q^{-1}(\log N)^{11}.
$$

Fix $0<\eta<1$ and $\varepsilon>0$, and choose $v>0$ sufficiently small that $\theta v<\eta$ and $2\theta v<\varepsilon$. If $W(P)\le P^{1-\eta}$, then $R(P)\le N^{1-\eta}(\log N)^2=o(NQ^{-v})$. Hence $|R_2(P)|\gg_v NQ^{-v}$. Dividing the second moment by the square of this lower bound counts at most

$$
\ll_v NQ^{-1+2v}(\log N)^{11}
\ll_{\eta,\varepsilon} N^{187/200+\varepsilon}
$$

such primes. The argument only needed the count of pairs with coefficient $3$, which proves the stronger single-factor assertion. Values $\eta\ge1$ follow by inclusion from any fixed $0<\eta'<1$. Summing over the intervals with right endpoints $X,(1-\lambda)X,(1-\lambda)^2X,\ldots$ proves the cumulative estimate. The assertion for the series follows by taking $\eta=1/2$ and using dyadic summation with $0<\varepsilon<s-187/200$. [Li, §4, p. 52](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf#page=5)

## A logarithmic threshold for the fixed factor 3

For some constant $c>0$, the fixed coefficients also give

$$
\#\left\{P\le X:P\ \mathrm{prime},\
\#\{(p,q):2p+3q=P,\ p,q\ \mathrm{prime}\}
\le cP/(\log P)^2\right\}
\ll X^{187/200}(\log X)^{11}.
$$

It suffices to strengthen the major-arc estimate above to $R_1(P)\gg N$ for all primes in the fixed interval. Suppose this failed. The positive lower estimate already proved would give a sequence $N\to\infty$ and primes $P$ with $R_1(P)/N\to0$. Equation (8.1) and the lower bound in §8 case (ii) force the existence of an exceptional conductor $r=\widetilde r$ on this sequence, and $\omega\to0$. Thus $1-\widetilde\beta\to0$, and Lemma 5.1 implies $r\to\infty$.

In Li's notation $a_3=-P$. For $j=1,2,3$, Lemma 3.2(b) gives
$$
|S_j|/S\ \le\prod_{\substack{\ell\mid r,\ \ell\ge5\\\ell\ \mathrm{prime}}}(\ell-2)^{-1}.
$$
Indeed none of these primes divides $a_j$, and any additional factors in the lemma are at most one. The conductor of a nonprincipal primitive real character has squarefree odd part and its power-of-two part is at most $8$. In particular $r\le24\prod_{\ell\mid r,\,\ell\ge5}\ell$. Since $\ell-2\ge\sqrt{\ell}$ for $\ell\ge5$, the product displayed above is at most $\sqrt{24/r}$, which tends to zero. Lemmas 3.2(a) and 3.3 give $S\gg1$, $J\gg N$ and $|J_j|\ll N$ for our fixed coefficients. Thus $\sum_{j=1}^3 |J_jS_j|=o(NS)$. [Li, Lemmas 3.2–3.3, p. 50](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf#page=3) · [Classification of real primitive characters, §2](https://w3.impa.br/~goncalves/NotesDavenport.pdf#page=11)

The remaining error estimates also improve on this sequence. By Lemma 7.4, $I_1=o(1)$ for each coefficient as $\omega\to0$, and (7.10) gives $I_2\le I_1$. Equations (7.7)–(7.9) therefore yield $W_j(Q),W_j(B^{1+\lambda})=o(\sqrt N)$, where this $W_j$ is Li's auxiliary character sum. In the nine-term expansion of §6, (6.17)–(6.21) now bound $D_2,\ldots,D_6$ by $o(NS)$. Equation (6.10) gives $D_1=JS+o(NS)$. Equations (6.23)–(6.25) give $D_{6+j}=J_jS_j+o(NS)$ because the gcds of $r$ with $2$ and $3$ are bounded, its gcd with $P$ is one, and the exponent in the error may be taken smaller than $\theta$. It follows that $R_1(P)=JS+o(NS)\gg N$, contradicting the choice of the sequence. [Li, §6, pp. 55–57](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf#page=8) · [Li, §7, pp. 59–60](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf#page=12)

Choose $c>0$ sufficiently small. If the count in the display is at most $cP/(\log P)^2$, then $R(P)\le 2cN$ for sufficiently large $N$, and hence $|R_2(P)|\gg N$. The same Parseval bound divided by $N^2$ gives $O(NQ^{-1}(\log N)^{11})$. Summing over the fixed-ratio intervals proves the claim.

## An alternative that holds for every sufficiently large prime

Let $D(P)$ count the solutions of $P=2p+q$ with both $p,q$ prime. Huixi Li's Theorem 1, with $(a,b)=(2,1)$, gives the following inequality for every sufficiently large prime $P$:

$$
W(P)+D(P)\ \ge\ 0.34\,C_2\,\frac{P-1}{P-2}\,\frac{P}{(\log P)^2},
\qquad C_2=\prod_{\ell>2,\ \ell\ {\rm prime}}\left(1-\frac1{(\ell-1)^2}\right).
$$

Indeed the theorem counts distinct primes $p$ for which $2p$ and $P-2p$ are squarefree and $P-2p$ is either a prime or a product of two primes. Its extra singular factor from odd prime divisors of $ab=2$ is an empty product, and its constant $0.68/(ab)$ is $0.34$. Thus if $W(P)\le K$ for fixed $K$, there must be $\gg P/(\log P)^2$ representations of the other type $P=2p+q$. This leaves open whether every sufficiently large prime target has more than $K$ exact semiprime representations. [Huixi Li, *Additive representations of natural numbers*, Theorem 1, pp. 1000–1001](https://huixil.wordpress.com/wp-content/uploads/2023/06/additive-representations-of-natural-numbers.pdf#page=2)
