# The leading constant for almost every prime target in A347259

For prime \(P\), let \(W(P)\) count prime summands \(p\) such that \(P-2p\) is a product of exactly two primes, counted with multiplicity. Put
\[
 C_2=\prod_{\ell>2,\ \ell\ {\rm prime}}\left(1-\frac1{(\ell-1)^2}\right).
\]
There is an absolute constant \(C\) such that for every \(A>0\), all but \(O_A(X/(\log X)^A)\) primes \(3\le P\le X\) satisfy
\[
 \left|W(P)-C_2\,\frac{P\log\log P}{(\log P)^2}\right|
 \le C\frac{P}{(\log P)^2}.
\]
This identifies the leading constant for a set of prime targets of relative density one. The earlier power-saving bound for targets with unusually few representations applies at a smaller threshold. The four proposed missing counts remain open. [OEIS A347259](https://oeis.org/A347259) · [Power-saving exceptional-set estimate and uniform sieve bound](NaturalOrder.md)

Pham Van Khanh's preprint, Appendix F, uses a common prime exponential sum and the second moment of a product-frequency sum to study \(n=pq+s\) with \(p,q\) in disjoint intervals near \(\sqrt n\). Evans obtains asymptotic formulas for correlations between primes and semiprimes averaged over additive shifts. Here the small prime factors in the unrestricted residual \(P-2p\) produce the factor \(\log\log P\). [Pham Van Khanh, Theorem F.2](https://www.preprints.org/manuscript/202610.3061) · [Natalie Evans, *Correlations of Almost Primes*](https://arxiv.org/abs/2102.12297)

## A weighted count

Work on \(N/2\le P\le N\) with \(N\) large, and let \(R=N^{1/4}\). In sums over \(r\) below, \(r\) runs over the odd primes \(r\le R\). Write \(H=\sum_r1/r\), \(e(t)=\exp(2\pi i t)\), and
\[
 S(\alpha)=\sum_{2p\le N}(\log p)e(2p\alpha),\qquad
 T(\alpha)=\sum_r\sum_{rq\le N}(\log q)e(rq\alpha),
\]
where \(p,q\) are primes. Let \(F(P)=\int_0^1 S(\alpha)T(\alpha)e(-P\alpha)\,d\alpha\). This counts \(P=2p+rq\) with weight \((\log p)(\log q)\). A frequency \(rq\) has at most two ordered factorizations into primes, including the case of a square. Orthogonality, Cauchy–Schwarz on each frequency, and \(\sum_{q\le x,\ q\ {\rm prime}}\log^2 q\ll x\log(2x)\) therefore give
\[
 \int_0^1|T(\alpha)|^2\,d\alpha\ll NH\log N.
\]

Fix \(A\) and take \(B>A+20\). Put \(L=(\log N)^B\). Use the arcs of radius \(L/N\) on \(\mathbb R/\mathbb Z\) about all reduced fractions \(a/k\) with \(k\le L\). They are disjoint for large \(N\). Outside these arcs, Dirichlet approximation to \(2\alpha\) with parameter \(\lfloor N/L\rfloor\) gives a reduced \(a'/h\) with \(h\le N/L\) and \(|2\alpha-a'/h|\le1/(h\lfloor N/L\rfloor)\le 1/h^2\), after choosing representatives. If \(h\le L/2\), dividing by two gives a rational of reduced denominator at most \(L\) within \(L/N\) of \(\alpha\), a contradiction. Vaughan's exponential-sum estimate for the von Mangoldt function, with prime powers removed at cost \(O(\sqrt N\log^2N)\), now gives
\[
 |S(\alpha)|\ll (N/\sqrt L+N^{4/5})(\log N)^4
\]
on the minor arcs. Parseval applied to \(ST\) on these arcs shows that the number of integers \(P\) for which their contribution exceeds \(N\) in absolute value is \(O_A(N/(\log N)^A)\). Indeed the squared norm is \(O((N^2/L+N^{8/5})NH(\log N)^9)\), and \(H\ll\log\log N\). [Vaughan's bound and the Siegel–Walfisz theorem, stated as Theorems 5.3–5.4 in Zorin-Kranich](https://arxiv.org/pdf/1403.4085#page=12)

## The major arcs

Let \(V(\beta)=\int_0^N e(\beta t)\,dt\), and write \(c_k(b)=\sum_{(a,k)=1} e(ab/k)\), summing over residues modulo \(k\). For \(b=2\) or \(b=r\), uniformly for reduced \(a/k\), \(k\le L\), and \(|\beta|\le L/N\), the prime sum at \(\alpha=a/k+\beta\) satisfies
\[
 \sum_{bq\le N}(\log q)e(bq\alpha)
 =\frac{c_k(b)}{b\varphi(k)}V(\beta)
    +O_{B,D}\!\left(\frac{N}{b(\log N)^D}\right)
\]
for any fixed \(D>0\). To see the uniformity, first sum on \(q\le t\le N/b\) at the rational \(a/k\) without the factor \(e(bq\beta)\). For \(t\ge N^{1/2}\) apply Siegel–Walfisz on each reduced residue class modulo \(k\), choosing its logarithmic accuracy large enough to absorb the \(k\) classes. The primes dividing \(k\) have total weight at most \(\log k\). Removing higher prime powers from the von Mangoldt estimate costs \(O(\sqrt t\,\log^2 t)\). The main term is \(t c_k(ab)/\varphi(k)=t c_k(b)/\varphi(k)\). The trivial bound suffices for \(t<N^{1/2}\) since \(N/b\ge N^{3/4}\) for large \(N\). Partial summation with \(e(bq\beta)\) costs at most \(1+2\pi N|\beta|\) in the error, which the chosen accuracy absorbs. This argument allows common factors of \(b\) and \(k\). [Major-arc approximation, Tao, Proposition 24](https://terrytao.wordpress.com/2015/03/30/254a-notes-8-the-hardy-littlewood-circle-method-and-vinogradovs-theorem/)

The approximating sums are \(O(N)\) for \(S\) and \(O(NH)\) for \(T\), since \(|c_k(b)|\le\varphi(k)\). The total arc length is \(O(L^3/N)\). Thus after multiplying the two approximations and integrating, their cumulative error is \(O_{B,D}(NH L^3/(\log N)^D)=o(N)\) on choosing \(D>3B+3\). Summing over reduced \(a\) gives the coefficient
\[
 A_k(P,r)=\frac{c_k(2)c_k(r)c_k(P)}{\varphi(k)^2}.
\]
This function of \(k\) is multiplicative. For any prime \(\ell\), at least one of \(2,r,P\) is coprime to \(\ell\). Its Ramanujan sum modulo \(\ell^j\) vanishes for every \(j\ge2\), so \(A_{\ell^j}=0\). At primes \(\ell\notin\{2,r,P\}\) the value of \(A_\ell\) is \(-1/(\ell-1)^2\). The three distinct primes \(\ell=2,r,P\) each give \(A_\ell=1/(\ell-1)\). In particular
\[
 \sum_{k\ge1} k^{1/2}|A_k(P,r)|
 \le \prod_\ell(1+\ell^{1/2}/(\ell-1)^2)
       \prod_{\ell\in\{2,r,P\}}(1+\ell^{1/2}/(\ell-1))\ll1
\]
uniformly, so the tail for \(k>L\) has absolute sum \(O(L^{-1/2})\). The Euler product without absolute values is
\[
 \sum_{k\ge1}A_k(P,r)
 =2C_2\frac{r-1}{r-2}\frac{P-1}{P-2}.
\]

By Fourier inversion for the convolution of two interval indicators,
\(\int_{\mathbb R}V(\beta)^2e(-P\beta)\,d\beta=P\) for \(N/2\le P\le N\). Extending the integral from \(|\beta|\le L/N\) costs \(O(N/L)\) since \(|V(\beta)|\ll\min(N,|\beta|^{-1})\). The radius is common to all denominators, so this extension is made after summing over their numerators. Together with the uniform bound on the Euler tail, the major-arc contribution becomes
\[
 C_2 P\frac{P-1}{P-2}\sum_r\frac{r-1}{r(r-2)}
       +O(NH/\sqrt L)+o(N).
\]
The summand is \(1/r+1/(r(r-2))\), and the latter terms have bounded sum. Mertens' theorem gives \(H=\log\log P+O(1)\) uniformly for \(N/2\le P\le N\). Thus, outside the minor-arc exceptional set, \(F(P)=C_2P\log\log P+O(P)\). The minor-arc cutoff was \(N\), and both approximation errors are \(o(N)\) for each fixed \(A,B,D\). Together these bounds give an absolute constant in \(O(P)\) once \(N\) is sufficiently large in terms of \(A\).

## Passing from prime pairs to prime summands

The uniform two-form upper sieve gives \(O(P/(r(\log P)^2))\) solutions for a fixed odd prime \(r\le\sqrt P\) of \(P=2p+rq\). This bound holds while allowing all prime \(q\). Under \(q=2u+1,\ p=(P-r)/2-ru\), the local sieve excludes two distinct residues at every odd prime other than \(r,P\). In an interval of length \(\asymp P/r\), the error for squarefree modulus \(d\) is at most \(2^{\omega(d)}\). These are the uniform hypotheses used in the preceding sieve calculation. For odd \(P\), the residual \(P-2p\) is odd, so its prime factors are odd. [Uniform sieve calculation](NaturalOrder.md) · [Tao, fundamental lemma, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

Discard the representations with \(2p\le N/(\log N)^4\) or \(rq\le N/(\log N)^4\). These involve at most \(O(N/(\log N)^4)\) distinct \(p\), since \(2p+rq=P\). Each \(p\) has at most two ordered factorizations of its residual, so this changes \(F(P)/(\log N)^2\) and the unweighted count by at most \(O(N/(\log N)^4)\). For the remaining terms with \(r\le R\) one has \(q>r\), since \(rq>N/(\log N)^4>R^2\). Each such \(p\) now occurs once in the truncated sum.

On these terms the normalized weight differs from \(1\) by at most
\[
 \left|1-\frac{\log p\log q}{(\log N)^2}\right|
 \ll\frac{\log r+\log\log N}{\log N}.
\]
The fixed-\(r\) sieve bound, \(\sum_{r\le R}(\log r)/r\ll\log R\) and \(H\ll\log\log N\) show that replacing these weights by \(1\) costs \(O(P/(\log P)^2)\) in total. The remaining prime summands have smaller residual factor \(R<r\le\sqrt P\). Their total number is \(O(P/(\log P)^2)\) by the same sieve and \(\sum_{R<r\le\sqrt P,\ r\ {\rm prime}}1/r=O(1)\). Consequently
\[
 W(P)=\frac{F(P)}{(\log N)^2}+O\!\left(\frac P{(\log P)^2}\right).
\]
Since \(\log N-\log P=O(1)\), changing to \((\log P)^2\) in the leading term costs \(O(P\log\log P/(\log P)^3)\). Summing the exceptional counts over dyadic intervals proves the stated estimate. The proof concerns the normal order among prime targets and gives no pointwise lower bound for all sufficiently large primes.
