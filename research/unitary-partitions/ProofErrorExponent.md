# The positive and negative error exponents of A301981 and A301982

Let $\beta=\sup_{\zeta(\rho)=0,\,0<\Re\rho<1}\Re\rho$. The existence and symmetry of the nontrivial zeros give $1/2\le\beta\le1$. For $w(m)=\sum_{d\mid m,\ (d,m/d)=1}d$, let $a_n$ be the coefficient of $z^n$ in either product

$$
G_u(z)=\prod_{m\ge1}(1-z^m)^{-w(m)},\qquad
G_d(z)=\prod_{m\ge1}(1+z^m)^{w(m)}.
$$

These give A301981 and A301982, respectively. Set $A=\zeta(2)$ for $G_u$ and $A=3\zeta(2)/4$ for $G_d$. Write $B=3(A/4)^{1/3}$, $E_n=\log a_n-Bn^{2/3}$, $E_n^+=\max(E_n,0)$, and $E_n^-=\max(-E_n,0)$. [A301981](https://oeis.org/A301981) · [A301982](https://oeis.org/A301982) · [Distribution of zeta zeros](https://dlmf.nist.gov/25.10#i)

**Theorem.** For each product separately,

$$
\limsup_{n\to\infty}\frac{\log(1+E_n^+)}{\log n}
=\limsup_{n\to\infty}\frac{\log(1+E_n^-)}{\log n}
=\inf\{\theta\ge0: |E_n|=O(n^\theta)\}
=\frac{1+\beta}{6}.
$$

In particular, for either single sign, $E_n^\pm=O_\epsilon(n^{1/4+\epsilon})$ for every $\epsilon>0$ is equivalent to the Riemann hypothesis. The infimum allows the possibility that the bound at the exact exponent fails.

## Upper bound from a zero-free half-plane

Put $S=(1+\beta)/2$, $L(t)=\log G(e^{-t})$ and $R(t)=L(t)-A/t^2$. With $Q(s)=1$ or $1-2^{-s}$ for the two products in the order displayed above, the Mellin transform is

$$
M(s)=\int_0^\infty L(t)t^{s-1}\,dt=
\frac{\Gamma(s)\zeta(s+1)\zeta(s)\zeta(s-1)Q(s)}{\zeta(2s-1)}
\qquad(\Re s>2).
$$

Indeed the local Dirichlet factor for $w$ is $(1-p^{1-2s})/((1-p^{-s})(1-p^{1-s}))$, while expanding the logarithm gives the factor $\zeta(s+1)$ for $G_u$. The identity $G_d(z)=G_u(z)/G_u(z^2)$ gives $Q$ for $G_d$. Absolute convergence permits termwise Mellin inversion on $\Re s=3$.

First suppose $\beta<1$ and fix $S<b<1$. Put $\delta=2b-1-\beta>0$. At $|T|\ge4$ the closed disk centered at $2+iT$ of radius $D=2-\beta-\delta/2$ contains neither a zero nor the pole of $\zeta$. An analytic logarithm $f=\log\zeta$ there satisfies $|f(2+iT)|\le\log\zeta(2)$ with the Euler-product normalization. On this disk $\Re f\ll_b\log(2+|T|)$ by the polynomial strip bound for $\zeta$ from Euler–Maclaurin. On the smaller disk of radius $d=2-\beta-\delta$ we have $|f|\ll_{b,\beta}\log(2+|T|)$. Indeed, taking $g=f-f(2+iT)$ and $H=1+\max\Re g$, Schwarz's lemma applied to $g/(2H-g)$ gives $|g|\le 2Hd/(D-d)$. This gives polynomial growth of $1/\zeta(\sigma+iT)$ for $\beta+\delta\le\sigma\le2$. The reciprocal Dirichlet series bounds it for $\sigma\ge2$. [Euler–Maclaurin formula for zeta](https://dlmf.nist.gov/25.2#iii)

It follows that on the strip $b\le\Re s\le3$ the reciprocal denominator has polynomial growth at large height. The numerator zeta factors also grow polynomially there, $Q$ is bounded, and $\Gamma$ decays exponentially in $|\Im s|$. The ratio $\zeta(s)/\zeta(2s-1)$ tends to 2 at $s=1$. Shifting the inverse Mellin integral to $\Re s=b$ thus crosses just the pole at 2, of residue $A$. The horizontal integrals tend to zero and the new vertical integral is $O_b(t^{-b})$ for $0<t\le1$. Hence $R(t)=O_b(t^{-b})$. [Stirling's estimate](https://dlmf.nist.gov/5.11#i)

For these exact products the individual-coefficient saddle estimate gives $u_n\sim(2A/n)^{1/3}$ with $\log a_n\ge L(u_n)+nu_n-O(\log n)$. The upper estimate $\log a_n\le L(t)+nt$ holds for every $t>0$ by positivity. Since $\min_{t>0}(A/t^2+nt)=Bn^{2/3}$, use $u_n$ for the lower estimate and the minimizer $(2A/n)^{1/3}$ for the upper one. This gives $|E_n|=O_b(n^{b/3})$. If $\beta=1$, the unconditional estimate $E_n=o(n^{1/3})$ gives the desired upper exponent $S/3=1/3$ directly. [Individual-coefficient estimates and proof](https://github.com/jacklarmer/open-math-agents/blob/4c0bcbf05229dcc97d97d8895523310740332b44/research/unitary-partitions/IndividualCoefficientRefinement.md)

## A pole beyond each smaller exponent

Fix $1/2<b<S$. By definition of the supremum there is a nontrivial zero $\rho$ with $\Re\rho>2b-1$. It is nonreal because $\zeta(x)<0$ on $0<x<1$, by the alternating eta series. Start at $z_0=\rho$ and iterate $z_{j+1}=(1+z_j)/2$. These points approach the pole at 1, which has a punctured neighborhood free of zeros. At the first step from a zero to a nonzero value, put $s_0=z_{j+1}$. Then

$$
b<\frac{1+\Re\rho}{2}\le\Re s_0<1,\qquad
\zeta(2s_0-1)=0,\qquad \zeta(s_0)\ne0 .
$$

The other numerator factors are finite and nonzero. In fact $\Re(s_0+1)>1$, $s_0-1$ is nonreal with negative real part, $\Gamma$ has no zeros and $|2^{-s_0}|<1$. Thus $M$ has a nonreal pole with real part greater than $b$ even if some original denominator zeros are canceled. [Zeta zeros and trivial zeros](https://dlmf.nist.gov/25.10#i) · [Gamma function](https://dlmf.nist.gov/5.2)

The Mellin transform of $R$ restricted to $(0,1)$ has the meromorphic continuation

$$
F(s)=M(s)-\frac{A}{s-2}-\int_1^\infty L(t)t^{s-1}\,dt.
$$

The last integral is entire since $L(t)=O(e^{-t})$ for $t\ge1$. Thus $F$ has the pole $s_0$, but is regular at every real $x>b$. At 2 the residue has been subtracted, at 1 the ratio is removable, and elsewhere $\zeta(2x-1)\ne0$ since $2x-1>0$.

## Each coefficient sign detects the pole

Take $e=1$ or $e=-1$. An eventual bound $eE_n\le Cn^{b/3}$ implies the one-sided radial bound $eR(t)\le C't^{-b}$ near zero. For $e=1$, the real function $Bx^{2/3}-tx$ has maximum $A/t^2$ at $x_*=(2B/(3t))^3$. Up to $n\le(4B/t)^3$, the errors add at most $O(t^{-b})$ to each exponent. Counting all these terms costs $O(\log(1/t))$ after taking logarithms. Above the cutoff, $\log a_n\le2Bn^{2/3}\le nt/2$ for small $t$, so that part of the sum is $O(t^{-1})$. For $e=-1$, keep only $m=\lceil x_*\rceil$ in the generating function. Then $Bm^{2/3}-tm\ge A/t^2-t$ and $E_m\ge-O(t^{-b})$. This proves the respective upper and lower radial bounds.

Choose $0<c<1$ so $g(t)=C't^{-b}-eR(t)\ge0$ for $0<t<c$. Its transform, initially convergent for $\Re s>2$, continues as

$$
H(s)=\frac{C'c^{s-b}}{s-b}-eF(s)+e\int_c^1 R(t)t^{s-1}\,dt .
$$

This function is regular at every real $x>b$. For completeness, the Mellin integral of $g$ therefore converges at every such $x$. Otherwise its real abscissa of convergence $\alpha>b$ would lie in a disk where $H$ is holomorphic. Choose $a>\alpha$ sufficiently close to $\alpha$ that the Taylor series for $H(a-z)$ reaches some real $a-z<\alpha$ with $z>0$. Its coefficient of $z^j$ is $\int_0^c g(t)t^{a-1}(-\log t)^j\,dt/j!$, by differentiating on the half-plane of convergence. Monotone convergence sums this series to the original integral at $a-z$, a contradiction. Absolute locally uniform convergence now makes $H$ holomorphic throughout $\Re s>b$. Yet its displayed continuation has the pole of $-eF$ at $s_0$. This contradicts the proposed eventual bound for each choice of sign.

Thus for every $1/2<b<S$, both $E_n^+/n^{b/3}$ and $E_n^-/n^{b/3}$ are unbounded. Taking $b\uparrow S$ gives the lower exponent $S/3$ for each sign. The upper estimate gives the reverse inequalities and the same infimum for $|E_n|=\max(E_n^+,E_n^-)$. Symmetry of the zeros identifies $\beta=1/2$ with the Riemann hypothesis.

**If a zero attains the supremum.** Suppose $\Re\rho=\beta$ for a nontrivial zero. Then $\beta<1$, $S>\beta$, and $s_0=(1+\rho)/2$ gives an uncanceled pole on $\Re s=S$, since $\zeta(s_0)\ne0$ by definition of $\beta$. In this case both $\limsup E_n^+/n^{S/3}$ and $\limsup E_n^-/n^{S/3}$ are strictly positive. Indeed, if either limsup were zero, the coefficient transfer above, with $b=S$ and arbitrarily small $C>0$, would give $eR(t)\le\epsilon t^{-S}$ eventually for every $\epsilon>0$. The cutoff for $e=1$ adds at most $C(4B)^S t^{-S}+O(\log(1/t))$. For $e=-1$ the single summand costs at most $C\lceil x_*\rceil^{S/3}+t$. Form $H$ with this $\epsilon$ in place of $C'$ and $S$ in place of $b$. Landau's argument still gives convergence on $\Re s>S$. Positivity there implies $h|H(s_0+h)|\le hH(S+h)\to\epsilon$ as $h\downarrow0$, since $F$ is regular at the real point $S$. At the nonreal point $s_0$, the left side tends to the nonzero residue magnitude for a simple pole, and to infinity for a higher-order pole. Taking $\epsilon$ arbitrarily small gives the contradiction for each sign. [Boundary argument for the quarter-power case](https://github.com/jacklarmer/open-math-agents/blob/4c0bcbf05229dcc97d97d8895523310740332b44/research/unitary-partitions/TwoSidedOscillation.md)

An earlier combinatorial criterion for the Riemann hypothesis was established by Julien Bureaux and Nathanaël Enriquez for planar lattice convex chains. Their counting function and constants differ from the two unitary-divisor products treated here. [Bureaux and Enriquez, *On the number of lattice convex chains*, Discrete Analysis 2016:19](https://doi.org/10.19086/DA1013) · [Authors’ paper](https://arxiv.org/abs/1603.09587)
