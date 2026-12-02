# The order of the representation count in A347259

For a prime $P$, let $W(P)$ count primes $p$ for which $P-2p$ is a positive integer with exactly two prime factors, counted with multiplicity. Write $L(x)=x\log\log x/(\log x)^2$ for $x>e$. There are absolute constants $c,C>0$ such that $W(P)\le C L(P)$ for every sufficiently large prime $P$, and
\[
 \#\{3\le P\le X:P\text{ prime},\ W(P)\le cL(P)\}
 \ll \frac{X^{187/200}(\log X)^{11}}{\log\log X}.
\]
Thus $W(P)$ has order $L(P)$ for almost every prime. Whether the four specific counts $41,666,1277,2701$ ever occur remains open. The registered sequence gives the least prime realizing a count, with zero assigned when no such prime exists. [OEIS A347259](https://oeis.org/A347259) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/aca367c00a471c292c8b05866d2da2f1425ba841/statements/oeis-a347259.lean)

## Lower bound on a short proportional interval

Fix a sufficiently small positive absolute $\lambda$, set $Q=N^{13/200}$, $Y=\exp(\sqrt{\log N})$, and consider primes $(1-\lambda)N\le P\le N$. Use Hongze Li's arcs for this $N,Q$. Let $\mathcal R$ consist of the odd primes $r\le Y$, omitting divisors of the exceptional conductor $d\le Q$ if one exists. These arcs and this set of coefficients are independent of the target $P$. For each $r$ use Li's coefficients $(a_1,a_2)=(2,r)$. For all large $N$, $r^2\le Q$ and $P$ is coprime to $2r$. [Hongze Li, *A numerical bound for small prime solutions of some binary equations*, §§2–4](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf)

Write $M_r(P)$ for Li's major-arc integral. Uniformly for $r\in\mathcal R$ and these prime targets,
\[
 M_r(P)\gg N/(2r).
\]
Here is the uniformity argument. If the bound failed, there would be a sequence with $N\to\infty$ and $2r M_r(P)/N\to0$. Li's (8.1) excludes the case with no exceptional character. Since $P>d$, §8 case (ii) applies, and its lower estimate after (8.5) forces $\omega=(1-\widetilde\beta)\log Q\to0$. Lemma 5.1 then gives $d\to\infty$. In Lemma 3.2(b), every prime $\ell\ge5$ dividing $d$ is coprime to $2rP$. The odd part of a primitive real conductor is squarefree and its 2-part is at most 8. Therefore each surviving exceptional series satisfies
\[
 |S_j|/S \le \prod_{\substack{\ell\mid d\\\ell\ge5}}(\ell-2)^{-1}
 \le \sqrt{24/d}.
\]
The product is over primes and uses $\ell-2\ge\sqrt\ell$. Lemmas 3.2(a) and 3.3 give $S\gg1$, $J\gg N/(2r)$ and $|J_j|\ll N/(2r)$ uniformly. [Li, Lemmas 3.2, 3.3 and 5.1](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf#page=3) · [Primitive real characters, §2](https://w3.impa.br/~goncalves/NotesDavenport.pdf#page=11)

For completeness, Lemma 7.4 gives $I_1=o(1)$ along this sequence, and $I_2\le I_1$. Equations (7.7)–(7.9) give $W_j(Q), W_j(B^{1+\epsilon})=o(\sqrt N/a_j)$ for Li's auxiliary character sums. Their hypotheses hold uniformly since $Y=N^{o(1)}$. In the expansion (6.10), (6.17)–(6.25), divide errors by $NS/(2r)$. Terms involving the auxiliary sums tend to zero by these scaled bounds. The conductor gcds with $2,r,P$ are at most $2,1,1$ respectively. The remaining power errors tend to zero for a sufficiently small fixed error exponent, since $Q=N^{13/200}$, the coefficients are $N^{o(1)}$, and $(2r)^{1-\widetilde\beta}=O(1)$ by Lemma 5.1. This gives $M_r(P)=JS+o(NS/(2r))$, contradicting the chosen sequence. [Li, §§6–8](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf#page=8)

Put $H=\sum_{r\in\mathcal R}1/r$. Mertens' theorem gives $\sum_{r\le Y}1/r=\frac12\log\log N+O(1)$ over primes. The discarded primes up to $(\log N)^2$ have reciprocal sum $O(\log\log\log N)$, and there are $O(\log N)$ distinct prime factors in $d$. The discarded primes above that split contribute $O(1/\log N)$. Thus $H\asymp\log\log N$, and the sum of the major-arc integrals is $\gg NH$.

## A common minor-arc estimate

Let $e(x)=\exp(2\pi i x)$. With $p,q$ running over primes, put
\[
 S_*(\alpha)=\sum_{N^{1-\lambda}<2p\le N}(\log p)e(2p\alpha),\qquad
 T(\alpha)=\sum_{r\in\mathcal R}\sum_{N^{1-\lambda}<rq\le N}(\log q)e(rq\alpha).
\]
Here $q>N^{1-\lambda}/Y>Y$, so the smaller prime in the frequency $rq$ is exactly $r$. All frequencies in $T$ are distinct. Orthogonality and the elementary Chebyshev upper estimate give
\[
 \int_0^1 |T|^2 \ll \sum_{r\in\mathcal R} (N/r)\log N=NH\log N.
\]
Li's Lemma 4.1 for the single coefficient 2 bounds $|S_*|$ on the common minor arcs by $O(N Q^{-1/2}(\log N)^5)$. Parseval applied to the product $S_*T$ restricted to those arcs bounds the sum over all integers $m$ of squared minor-arc Fourier coefficients by $O(N^3Q^{-1}H(\log N)^{11})$. [Li, Lemma 4.1 and its application of Parseval](https://files.sciengine.com/pdfs/1006-9283/ew6K5XwKuBP63MkCq.pdf#page=5)

For each $P$, any contributing $p$ determines $rq=P-2p$ and thus uniquely determines $r,q$. The full Fourier coefficient is consequently at most $W(P)(\log N)^2$. If $W(P)\le cL(P)$ with $c$ sufficiently small, the summed minor-arc coefficient has absolute value $\gg NH$. Dividing the squared-norm bound by $(NH)^2$ gives $O(N^{187/200}(\log N)^{11}/\log\log N)$ exceptions in this interval. Summing over $N=X,(1-\lambda)X,\ldots$ gives the stated cumulative bound, since these terms decay geometrically up to logarithmic factors.

## Upper bound for every prime target

For $P$ an odd prime, write the two prime factors of each residual as $r\le q$. Both are odd and $r\le\sqrt P$. Put $q=2u+1$ and $p=(P-r)/2-ru$. The admissible $u$ lie in an interval of length at most $U=\lfloor P/(2r)\rfloor+1$. Take $z=U^{1/8}$. The two forms are injective, so at most $2z+O(1)$ choices yield a positive prime value at most $z$ in either form.

For odd primes $\ell<z$ other than $r$, exclude the two roots of the forms modulo $\ell$. Each form has exactly one root, and a common root would imply $\ell\mid 2p+rq=P$, whereas $P>z$. The sieve product over these primes is $O((\log z)^{-2})$ by Mertens' theorem. Omitting $r$ changes the product by at most $3$. For a squarefree product $d$ of the sifting primes, the Chinese remainder theorem gives $2^{\omega(d)}$ simultaneous classes with total counting error at most $2^{\omega(d)}$ in an interval of length $U$. The dimension-two upper sieve with $D=U^{1/2}$ applies with $z=D^{1/4}$. Its dimension bound follows from the same Mertens product on each subinterval. The summed error is $O(D\log(2D))$, since $2^{\omega(d)}\le\tau(d)$. This gives $O(U/(\log U)^2)$ choices, including those with small prime values. Here all constants are independent of $P$ and $r$. Since $\log U\asymp\log P$, summing over $r\le\sqrt P$ gives the uniform upper bound. [Terence Tao, *Some sieve theory*, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

The analytic estimates above are a written argument. The accompanying [Lean source](VaryingFactor.lean) verifies uniqueness of the split prime products and the finite counting inequality for the registered representation function. An earlier single-factor estimate appears in the [project's prime-target note](https://github.com/jacklarmer/open-math-agents/blob/242bfc0f19a354caa2b6ecac881f0f8f5b417e10/research/oeis-a347259/PrimeTargetExceptionalExponent.md).
