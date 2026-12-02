# A Riemann hypothesis criterion from the coefficients of A301981 or A301982

Let $w(m)=\sum_{d\mid m,\ (d,m/d)=1}d$. Take either generating function

$$
G_u(z)=\prod_{m\ge1}(1-z^m)^{-w(m)},\qquad
G_d(z)=\prod_{m\ge1}(1+z^m)^{w(m)},
$$

and put $a(n)=[z^n]G(z)$. These are the sequences A301981 and A301982, respectively. Each $a(n)$ is positive, since a part of size $n\ge1$ can use at least one color. Set $A=\zeta(2)$ for $G_u$ and $A=3\zeta(2)/4$ for $G_d$, and write $B=3(A/4)^{1/3}$. [A301981](https://oeis.org/A301981) · [A301982](https://oeis.org/A301982)

**Theorem.** For either sequence separately, the Riemann hypothesis is equivalent to the following bound holding for every $\varepsilon>0$.

$$
\log a(n)=B n^{2/3}+O_{\varepsilon}\!\left(n^{1/4+\varepsilon}\right)
\qquad(n\to\infty).
$$

Both implications are proved below. For each registered sequence, Lean also verified the implication from the coefficient bound to Mathlib's Riemann hypothesis. The reverse implication uses the contour shift and the individual-coefficient estimate in this paper. The unconditional oscillations of order $n^{1/4}$ occur for both signs. [Formal implications](lean/CoefficientImpliesRH.lean) · [Explicit Lean statements](lean/QuarterErrorGuards.lean) · [Two-sided oscillation proof](https://github.com/jacklarmer/open-math-agents/blob/4c0bcbf05229dcc97d97d8895523310740332b44/research/unitary-partitions/TwoSidedOscillation.md)

## The Mellin transform of the logarithm

For $t>0$ let $L(t)=\log G(e^{-t})$. We use $c=3$. The unitary divisor sum is multiplicative and $w(p^j)=1+p^j$ for $j\ge1$. Its Dirichlet series has local factor

$$
1+\sum_{j\ge1}(1+p^j)p^{-js}
=\frac{1-p^{1-2s}}{(1-p^{-s})(1-p^{1-s})}.
$$

These products converge absolutely for $\Re s>2$, as follows by majorization by the ordinary divisor-sum series $\zeta(\Re s)\zeta(\Re s-1)$. In the unrestricted case $L(t)=\sum_{m,l\ge1}w(m)e^{-lmt}/l$. In the distinct-color case $L_d(t)=L_u(t)-L_u(2t)$. Thus if $Q(s)=1$ for $G_u$ and $Q(s)=1-2^{-s}$ for $G_d$, then

$$
\int_0^\infty L(t)t^{s-1}\,dt=M(s),\quad
M(s)=\frac{\Gamma(s)\zeta(s+1)\zeta(s)\zeta(s-1)Q(s)}
                  {\zeta(2s-1)}\qquad(\Re s>2).
$$

Termwise integration follows from the absolute Dirichlet sums at $\Re s$. Mellin inversion of $e^{-x}$ applied termwise on $\Re s=c$ gives

$$
L(t)=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty} M(s)t^{-s}\,ds.
$$

Indeed $\int_{\mathbb R}|\Gamma(c+iv)|\,dv<\infty$ by Stirling's estimate, and $\sum_{m,l}w(m)(lm)^{-c}/l<\infty$. At large $t$, $L(t)=O(e^{-t})$ by the displayed exponential sum (factor out $e^{-t}$ for $t\ge1$ and dominate the remaining series at $t=1$). [NIST DLMF, Mellin inversion](https://dlmf.nist.gov/2.5#i) · [NIST DLMF, Stirling's expansion](https://dlmf.nist.gov/5.11#i)

## Assuming RH, shift the contour

Fix $0<\eta<1/8$ and set $b=3/4+\eta$. Under RH, $\zeta(2s-1)$ has no zeros for $\Re s\ge b$. At $s=1$ the ratio $\zeta(s)/\zeta(2s-1)$ has removable value $2$, by the residue $1$ of $\zeta$ at $1$. The only pole of $M$ in $b\le\Re s\le c$ is at $s=2$, and its residue is $\Gamma(2)\zeta(3)\zeta(2)Q(2)/\zeta(3)=A$. [NIST DLMF, analytic properties of zeta](https://dlmf.nist.gov/25.2) · [NIST DLMF, the zeros of zeta](https://dlmf.nist.gov/25.10)

For clarity, a polynomial reciprocal bound suffices on the entire shifted strip. On each fixed bounded strip $\alpha\le\Re z\le\beta$ with $\alpha>-1$, Euler–Maclaurin summation through the periodic Bernoulli polynomial of order two gives $\zeta(z)=O_{\alpha,\beta}((1+|\Im z|)^2)$ for $|\Im z|\ge2$. The integral remainder is bounded there by a constant times $|z(z+1)|\int_1^\infty x^{-\alpha-2}\,dx$. [NIST DLMF, Euler–Maclaurin representations](https://dlmf.nist.gov/25.2#iii)

Set $d=2\eta$. For $|T|\ge4$ consider the disk of radius $R=3/2-d/2$ about $2+iT$. The closed disk lies in $\Re z>1/2$ and avoids the pole at $1$. Under RH it admits an analytic branch $f=\log\zeta$ normalized at the center by the absolutely convergent Euler-product logarithm, so $|f(2+iT)|\le\log\zeta(2)$. On the disk $\Re f=\log|\zeta|\le C_d\log(2+|T|)$ by the preceding estimate. To bound the whole analytic logarithm, take $g=f-f(2+iT)$ and $H=1+\max\Re g$ on the closed disk. The function $g/(2H-g)$ has modulus at most one there and vanishes at the center. Schwarz's lemma bounds its modulus on the concentric disk of radius $r=3/2-d$ by $r/R$, whence $|g|\le 2Hr/(R-r)$ there. In particular,

$$
|\zeta(\sigma+iT)^{-1}|\le(2+|T|)^{C'_d}
\qquad(1/2+d\le \sigma\le2).
$$

For $\sigma\ge2$ the absolutely convergent reciprocal Dirichlet series gives $|\zeta(\sigma+iT)^{-1}|\le\zeta(2)$. These bounds apply to $z=2s-1$ uniformly on the contour when $|\Im s|\ge2$. For bounded imaginary parts, the reciprocal is holomorphic there, including its zero at $z=1$.

All three numerator zeta factors have polynomial growth on the horizontal segments by Euler–Maclaurin, since $\Re(s-1)\ge-1/4+\eta>-1$. The factor $Q$ is bounded there. Stirling's estimate for $\Gamma(s)$ supplies $O((1+|\Im s|)^{c-1/2}e^{-\pi|\Im s|/2})$ uniformly on the strip at large height. For each fixed $0<t\le1$, $|t^{-s}|\le t^{-c}$, so the horizontal sides of the rectangle give zero in the limit. The integral left on $\Re s=b$ is absolutely bounded by $C_\eta t^{-b}$. The residue theorem now gives

$$
L(t)=A/t^2+O_\eta(t^{-b})\qquad(t\downarrow0).
$$

## Passing from the radial estimate to each coefficient

The unconditional individual-coefficient estimate for these two exact products supplies a positive parameter $u_n\sim(2A/n)^{1/3}$ such that

$$
\log a(n)\ge L(u_n)+nu_n-O(\log n).
$$

In the cited proof $u_n$ matches the mean to $n$ after removing the factor $(1-z)^{-1}$. The reserve consists of one unrestricted color of size one, or one distinct color at every power of two. [Individual-coefficient estimate and proof](https://github.com/jacklarmer/open-math-agents/blob/4c0bcbf05229dcc97d97d8895523310740332b44/research/unitary-partitions/IndividualCoefficientRefinement.md)

For every $u>0$ one has $A/u^2+nu\ge Bn^{2/3}$, with equality at $u=(2A/n)^{1/3}$. The shifted-contour estimate at $u_n$ therefore yields $\log a(n)\ge Bn^{2/3}-O_\eta(n^{b/3})$. For the upper bound, use $\log a(n)\le L(u)+nu$ at the minimizer of $A/u^2+nu$. This proves an absolute error $O_\eta(n^{1/4+\eta/3})$. For each requested $\varepsilon>0$, choose $0<\eta<\min(1/8,3\varepsilon)$.

## The coefficient bound excludes every zero off the critical line

Conversely, assume the stated coefficient bound for one of the two sequences. For each $3/4<b<1$ it gives

$$
\log a(n)=Bn^{2/3}+O(n^{b/3}).
$$

We first derive $L(t)=A/t^2+O_b(t^{-b})$ directly. For real $x\ge0$, the function $f_t(x)=Bx^{2/3}-tx$ has maximum $A/t^2$ at $x_*=(2B/(3t))^3$. For integers $1\le n\le(4B/t)^3$ the summands $a(n)e^{-nt}$ are bounded by $\exp(A/t^2+O_b(t^{-b}))$, and the logarithm of their number is $O(\log(1/t))$. For larger $n$ and sufficiently small $t$, $\log a(n)\le2B n^{2/3}\le nt/2$; this tail contributes $O(1/t)$ by a geometric sum. The constant coefficient contributes one. For a lower bound, take $n=\lceil x_*\rceil$. Then $f_t(n)\ge f_t(x_*)-t$ by monotonicity of $x^{2/3}$, and $n^{b/3}=O_b(t^{-b})$. These two bounds prove the radial estimate.

Consequently

$$
\frac{A}{s-2}+\int_0^1 \big(L(t)-A/t^2\big)t^{s-1}\,dt+
\int_1^\infty L(t)t^{s-1}\,dt
$$

is meromorphic for $\Re s>b$, with its only possible pole at $2$. The integrals are holomorphic there by locally uniform absolute convergence. This expression agrees in $\Re s>2$ with the Mellin integral above, and hence with its meromorphic continuation $M(s)$ throughout the connected half-plane. In particular $M$ cannot have a nonreal pole with real part greater than $b$.

If RH were false, reflection in the critical line would supply a nontrivial zero $\rho$ with $1/2<\Re\rho<1$ and $\Im\rho\ne0$. Here the zero-free line $\Re s=1$ is classical, and $\zeta(x)<0$ on $0<x<1$ follows from the alternating eta series. Form the sequence $z_0=\rho$, $z_{j+1}=(1+z_j)/2$. These points tend to $1$ and are all nonreal. The simple pole of $\zeta$ at $1$ has a punctured neighborhood free of zeros, so some first $j\ge0$ satisfies $\zeta(z_j)=0$ and $\zeta(z_{j+1})\ne0$. Put $s_0=z_{j+1}$. Then $3/4<\Re s_0<1$ and $\zeta(2s_0-1)=0$. All numerator factors of $M(s_0)$ are finite and nonzero. The gamma function has no zeros, $\zeta(s_0+1)\ne0$ by the Euler product, and $\zeta(s_0)\ne0$ by construction. The point $s_0-1$ has negative real part and nonzero imaginary part, so it is outside the negative even integers, the only zeros in that half-plane. In the distinct-color case $|2^{-s_0}|<1$ ensures $Q(s_0)\ne0$. Thus $s_0$ is an actual pole, for any multiplicity of the denominator zero. [NIST DLMF, zeta functional equation](https://dlmf.nist.gov/25.4) · [NIST DLMF, zero-free regions and trivial zeros](https://dlmf.nist.gov/25.10) · [NIST DLMF, gamma function](https://dlmf.nist.gov/5.2)

Finally choose $3/4<b<\Re s_0$. The pole contradicts the holomorphy obtained from the coefficient bound. This proves RH from either sequence separately.
