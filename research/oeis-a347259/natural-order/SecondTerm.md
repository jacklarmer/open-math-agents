# The second term in the A347259 prime representation count

Let \(W(P)\) count the primes \(p\) such that \(P-2p\) is a product of two primes, including a prime square. Write \(C_2=\prod_{\ell>2}(1-1/(\ell-1)^2)\), with the product over primes, and let \(B_1=\lim_{x\to\infty}(\sum_{r\le x,\ r\ {\rm prime}}1/r-\log\log x)\) be the Meissel–Mertens constant. Define
\[
 \kappa=B_1-\frac12+
       \sum_{\substack{r\ge3\\r\ {\rm prime}}}\frac1{r(r-2)} .
\]
For every fixed \(A>0\), all but \(O_A(X/(\log X)^A)\) primes \(3\le P\le X\) satisfy
\[
 W(P)=C_2\,\frac{P}{(\log P)^2}
        \bigl(\log\log P+\kappa\bigr)
      +O\!\left(\frac{P\log\log P}{(\log P)^3}\right).
\]
The implied constant in the displayed remainder can be taken absolute. The formula determines the constant inside the bounded error in the preceding [leading-term result](NormalOrderConstant.md). A pointwise exclusion of the four conjecturally missing representation counts remains open. [OEIS A347259](https://oeis.org/A347259)

Crişan and Erban identified the Meissel–Mertens secondary constant for the ordinary counting function of semiprimes. Their reciprocal-prime calculation also explains the cancellation of two \(\log 2\) terms below. In the present representation problem, parity removes the smaller factor \(2\), and the singular series contributes a further convergent prime sum. Related work by Pham Van Khanh treats an undilated prime plus a product of primes in two fixed intervals near the square-root scale. Evans studies prime–semiprime correlations averaged over shifts. [Crişan and Erban, §2.1](https://arxiv.org/pdf/2006.16491#page=5) · [Pham Van Khanh, Appendix F](https://www.preprints.org/manuscript/202610.3061) · [Evans](https://arxiv.org/abs/2102.12297)

## Comparison with explicit integrals

For each odd prime \(r\le\sqrt P\), set \(I_r(P)=\{u:r^2\le u\le P-4\}\) and
\[
 J_r(P)=\int_{I_r(P)}
   \frac{du}{\log((P-u)/2)\log(u/r)} .
\]
The integral over an empty set is zero. Define
\[
 {\mathcal M}(P)=C_2\,\frac{P-1}{P-2}
      \sum_{\substack{3\le r\le\sqrt P\\r\ {\rm prime}}}
        \frac{r-1}{r(r-2)}\,J_r(P).
\]
For any fixed \(A,D>0\), the number of primes \(3\le P\le X\) for which
\[
       |W(P)-{\mathcal M}(P)|>\frac{P}{(\log P)^D}
\]
is \(O_{A,D}(X/(\log X)^A)\).

To prove this, take \(N/2\le P\le N\) and write \(e(t)=\exp(2\pi i t)\). In the following sums \(p,q,r\) are primes. Use the unweighted sums
\[
 S(\alpha)=\sum_{2p\le N} e(2p\alpha),\qquad
 T(\alpha)=\sum_{3\le r\le\sqrt N}\ \sum_{r\le q\le N/r}e(rq\alpha).
\]
Every positive odd semiprime up to \(N\) occurs once in \(T\). Sorting includes the square \(r=q\) once. Since \(P\) is odd, its residual \(P-2p\) is odd. Consequently \(W(P)\) is exactly the \(P\)-th Fourier coefficient of \(ST\). Orthogonality gives \(\int_0^1|T|^2\le N\).

Take \(L=(\log N)^B\) with \(B>A+2D+30\). Use the arcs of common radius \(L/N\) around reduced \(a/k\) for \(k\le L\), on the circle \(\mathbb R/\mathbb Z\). These arcs are disjoint for all sufficiently large \(N\). Off the arcs, Dirichlet approximation to \(2\alpha\) with parameter \(\lfloor N/L\rfloor\) gives reduced denominator \(L/2<h\le N/L\) and error at most \(1/h^2\). Indeed a smaller denominator would place \(\alpha\) within \(L/N\) of a fraction of reduced denominator at most \(L\). Vaughan's estimate bounds every weighted prefix \(\sum_{p\le x}(\log p)e(2p\alpha)\), \(2\le x\le N/2\), by \(O((N/\sqrt L+N^{4/5})(\log N)^4)\). Here the removed prime powers contribute \(O(\sqrt N\log^2N)\). Partial summation against \(1/\log x\) gives the same upper bound for \(|S(\alpha)|\). By Parseval and the bound on \(\int |T|^2\), at most \(O_{A,D}(N/(\log N)^A)\) integer targets have a minor-arc contribution exceeding \(N/(8(\log N)^D)\) in absolute value. [Exponential-sum estimate and Siegel–Walfisz theorem, Zorin-Kranich, Theorems 5.3–5.4](https://arxiv.org/pdf/1403.4085#page=12)

Put \(\alpha=a/k+\beta\) on a major arc, and let \(c_k(b)\) denote the Ramanujan sum over the reduced residue classes modulo \(k\). Define
\[
 U(\beta)=\int_2^{N/2}\frac{e(2\beta y)}{\log y}\,dy,\qquad
 V_r(\beta)=\int_r^{N/r}\frac{e(r\beta y)}{\log y}\,dy .
\]
For \(b=2\) on the interval \([2,N/2]\) or \(b=r\) on \([r,N/r]\), the corresponding prime sum equals its integral multiplied by \(c_k(b)/\varphi(k)\), with uniform error \(O_{B,E}(N/(b(\log N)^E))\) for every fixed \(E>0\). To verify this for the varying endpoints, apply Siegel–Walfisz with partial summation to the unweighted prime count in each reduced residue class up to \(t\), \(N^{1/4}\le t\le N/b\). The modulus \(k\) is at most a fixed power of \(\log t\). Summing the class errors over at most \(L\) residues costs a fixed power of \(\log N\). The primes dividing \(k\) contribute \(O(\log(2k))\). On prefixes \(t<N^{1/4}\), both the count and its integral are \(O(N^{1/4})\), while \(N/b\ge\sqrt N\). The rational main term on a prefix is \(c_k(ab)\int_2^t dy/\log y\,/\,\varphi(k)\), and \(c_k(ab)=c_k(b)\). Subtract the two prefixes, counting a possible prime at the lower endpoint with error at most one. Finally partial summation against \(e(b\beta y)\) costs at most a factor \(1+2\pi N|\beta|\), absorbed by taking the initial logarithmic accuracy sufficiently large. [Major-arc approximation, Tao, Proposition 24](https://terrytao.wordpress.com/2015/03/30/254a-notes-8-the-hardy-littlewood-circle-method-and-vinogradovs-theorem/)

The sum of \(1/r\) over the outer prime range is \(O(\log\log N)\). The total length of the arcs is \(O(L^3/N)\). Multiplying the approximations and integrating costs \(O_{B,E}(NL^3\log\log N/(\log N)^E)\), using \(|U|\ll N\), \(|V_r|\ll N/r\) and \(|c_k(b)|\le\varphi(k)\). Choose \(E>3B+D+3\).

Summing over the reduced numerators gives the multiplicative factor
\[
 A_k(P,r)=c_k(2)c_k(r)c_k(P)/\varphi(k)^2 .
\]
For \(N\) large, \(2,r,P\) are distinct primes. At every \(\ell^j\), \(j\ge2\), one of the three arguments is coprime to \(\ell\), so \(A_{\ell^j}=0\). For prime \(\ell\notin\{2,r,P\}\), \(A_\ell=-1/(\ell-1)^2\). Each of the three exceptional primes gives \(A_\ell=1/(\ell-1)\). Thus
\[
 \sum_{k\ge1}A_k(P,r)=2C_2\frac{r-1}{r-2}\frac{P-1}{P-2},
 \qquad \sum_{k\ge1} k^{1/2}|A_k(P,r)|\ll1 .
\]
The second estimate follows from the convergent product with ordinary prime factors \(1+\sqrt\ell/(\ell-1)^2\) and at most three replacements by \(1+\sqrt\ell/(\ell-1)\). This is the step that uses primality of the target \(P\) to obtain the displayed local factor.

Monotonicity of \(1/\log y\) and integration by parts give
\[
 |U(\beta)|\ll\min(N,|\beta|^{-1}),\qquad
 |V_r(\beta)|\ll r^{-1}\min(N,|\beta|^{-1}).
\]
After summing the numerators, extending the integral past \(|\beta|\le L/N\) costs \(O(N/(rL))\), and extending \(k\le L\) costs \(O(N/(r\sqrt L))\). The error estimates use the two absolute bounds on \(A_k\) just proved. Fourier inversion evaluates the full integral of \(U(\beta)V_r(\beta)e(-P\beta)\) as \(J_r(P)/(2r)\) when \(r\le\sqrt P\), and as zero otherwise. Indeed \(u=rq\) in the continuous variables ranges from \(r^2\) to \(N\), while \(P-u=2p\) ranges from \(4\) to \(N\). For \(P\le N\) these restrictions give exactly \(I_r(P)\). The integrability of \(UV_r\) justifies inversion, and the convolution is continuous at the endpoints.

The major-arc contribution therefore equals \(\mathcal M(P)+o(N/(\log N)^D)\) uniformly on the dyadic interval. Combining this with the chosen minor-arc cutoff gives the asserted threshold \(P/(\log P)^D\) for sufficiently large \(N\). Summing the exceptional counts over dyadic intervals proves the comparison through \(X\).

## Extracting the constant

Set \(l=\log P\), \(v_r=\log(P/r)\), and \(M=P/l^5\). Uniformly for \(3\le r\le\sqrt P\), one has
\[
 J_r(P)=\frac{P-r^2}{l v_r}+O(P/l^3).
\]
On \(I_r(P)\) both logarithms in the integrand have arguments at least two, so discarding the portions \(u<M\) or \(P-u<M\) costs \(O(M)\). On the retained part, \(v_r\ge l/2\) and both actual logarithms are \(\gg l\). Comparing their reciprocals with \(1/(lv_r)\) gives the pointwise error
\[
 \ll \frac{1+\log(P/u)+\log(P/(P-u))}{l^3}.
\]
The integral of the numerator over \(0<u<P\) is \(3P\). The length of the retained part differs from \(P-r^2\) by at most \(2M+4\), including when \(P-4<r^2\le P\). This proves the uniform estimate.

Write \(h_r=(r-1)/(r(r-2))\). Chebyshev's estimate gives \(\sum_{3\le r\le\sqrt P}h_r r^2\ll\sqrt P\,\pi(\sqrt P)\ll P/l\), with sums over primes throughout this section. Since \(\sum h_r\ll\log l\), it follows that
\[
 {\mathcal M}(P)=\frac{C_2P}{l^2}
       \left(\sum_{3\le r\le\sqrt P}h_r\,\frac{l}{l-\log r}
             +O\!\left(\frac{\log l}{l}\right)\right).
\]
Here replacing \((P-1)/(P-2)\) by \(1\) costs \(O((\log l)/P)\) in the brackets.

The decomposition \(h_r=1/r+1/(r(r-2))\) separates the convergent sum. Its contribution equals \(\sum_{r\ge3}1/(r(r-2))+O(1/l)\). Indeed the omitted tail is \(O(P^{-1/2})\), and the extra multiplier differs from \(1\) by at most \(2\log r/l\), with \(\sum_{r\ge3}(\log r)/(r(r-2))<\infty\).

For the reciprocal part, Mertens' theorem gives
\[
 \sum_{3\le r\le\sqrt P}\frac1r=\log l-\log2+B_1-\tfrac12+O(1/l).
\]
The missing weight has the complementary contribution
\[
 \sum_{3\le r\le\sqrt P}\frac{\log r}{r(l-\log r)}
   =\int_2^{\sqrt P}\frac{dx}{x(l-\log x)}+O(1/l)
   =\log2+O(1/l).
\]
For the first equality use partial summation with \(\sum_{r\le x}(\log r)/r=\log x+O(1)\). The increasing weight \(1/(l-\log x)\) has supremum and total variation \(O(1/l)\) on this interval, and removing the term at \(2\) costs \(O(1/l)\). The second equality follows by integrating explicitly. Crişan and Erban obtain the same compensating \(\log 2\) in their count of ordinary semiprimes. [Crişan and Erban, (2.4), (2.7) and the calculation following (2.10)](https://arxiv.org/pdf/2006.16491#page=5)

Combining these sums gives \(\log l+\kappa+O((\log l)/l)\) in the brackets. Taking \(D=4\) in the singular-integral comparison completes the two-term estimate.
