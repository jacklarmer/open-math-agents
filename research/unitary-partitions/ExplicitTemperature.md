# A relative asymptotic at an explicit temperature for A301981 and A301982

Let $w(m)=\sum_{d\mid m,\ (d,m/d)=1}d$, and take $a_n=[z^n]G(z)$ for either of the following products.

| Sequence | $G(z)$ | $A$ |
|---|---|---|
| A301981 | $\prod_{m\ge1}(1-z^m)^{-w(m)}$ | $\zeta(2)$ |
| A301982 | $\prod_{m\ge1}(1+z^m)^{w(m)}$ | $3\zeta(2)/4$ |

**Theorem.** Put $\tau=(2A/n)^{1/3}$. As $n\to\infty$,

$$
a_n\sim
\frac{(2A)^{2/3}}{\sqrt{12\pi A}}\,n^{-2/3}
\,G(e^{-\tau})\,e^{n\tau}.
$$

Here $\tau$ is explicit in $n$, and the convergent product $G(e^{-\tau})$ retains the fluctuations in the exponential term. The proof uses the prime number theorem and the uniform lattice local limit theorem for these products. [A301981](https://oeis.org/A301981) · [A301982](https://oeis.org/A301982) · [Local limit theorem and exact-saddle formula](https://github.com/jacklarmer/open-math-agents/blob/a09ce13a5e016f5c0b52a8c353c0c7beb7a8dfe8/research/unitary-partitions/RelativeSaddle.md)

## Estimating the mean to less than one standard deviation

Set $F(t)=\sum_{m\ge1}w(m)e^{-tm}$ and $C_0=\zeta(2)/\zeta(3)$. We will show

$$
-F'(t)=2C_0t^{-3}+o(t^{-2}).
$$

Define $H(x)=x^2\sum_{a\ge1}a e^{-ax}=(x/(2\sinh(x/2)))^2$ and $H_1(x)=2H(x)-xH'(x)=x^3\sum_{a\ge1}a^2e^{-ax}$. Expanding $m=de$ with $(d,e)=1$ gives $-F'(t)=\sum_{(d,e)=1}d^2e\,e^{-tde}$. Inserting the Möbius indicator for coprimality and putting $d=ka$, $e=kb$ yields

$$
t^3(-F'(t))-2C_0=\sum_{k\ge1}\frac{\mu(k)}{k^3}S_1(tk^2),\qquad
S_1(v)=\sum_{b\ge1}\frac{H_1(vb)-2}{b^2}.
$$

Indeed $t^3 k^3a^2 b e^{-tk^2ab}$ summed over $a$ equals $k^{-3}b^{-2}H_1(tk^2b)$. The function $H_1$ is bounded on $(0,\infty)$, with limit $2$ at zero and exponential decay up to polynomial factors at infinity. This justifies all rearrangements by absolute convergence and gives $-F'(t)\ll t^{-3}$ on the positive axis.

Write $f(x)=(H(x)-1)/x^2$ and $f_1(x)=(H_1(x)-2)/x^2=-xf'(x)$. The even Taylor expansion of $H$ at zero makes $f$ and $f_1$ smooth there. At infinity $f_1(x)=-2/x^2+O(xe^{-x})$ and $f_1'(x)=O(x^{-3})$, as follows from the displayed exponential series. Thus $f_1$ and $f_1'$ are integrable. Since $xf(x)$ tends to zero at both ends, integration by parts gives $\int_0^\infty f_1=\int_0^\infty f=-1/2$. For the last integral, $f$ is the derivative of $1/x-1/(e^x-1)$, which has limits $1/2$ and $0$. Comparing $v\sum_{b\ge1}f_1(vb)$ with its integral on intervals of length $v$ costs at most $v\int_0^\infty |f_1'|$. Hence

$$
S_1(v)=v^2\sum_{b\ge1}f_1(vb)=-v/2+O(v^2)\quad(0<v\le1).
$$

Also $S_1$ is bounded for all $v>0$ and continuously differentiable on compact subintervals of $(0,\infty)$ by the exponential decay of $H_1$ and $H_1'$.

Use the two consequences of the prime number theorem $M(y)=\sum_{k\le y}\mu(k)=o(y)$ and $\sum_{k\le y}\mu(k)/k=o(1)$. Fix $0<\delta<1<D$ and set $X=t^{-1/2}$. For $k\le\delta X$ the linear term of $S_1$ contributes $-(t/2)\sum_{k\le\delta X}\mu(k)/k=o(t)$, while the remainder costs $O(t^2\sum_{k\le\delta X} k)=O(\delta^2t)$. For $k>DX$, boundedness of $S_1$ gives $O(t/D^2)$. In the middle range the weight $k^{-3}S_1(tk^2)$ equals $X^{-3}g(k/X)$, where $g(y)=y^{-3}S_1(y^2)$ has bounded derivative on $[\delta,D]$. Partial summation and $\sup_{\delta X\le u\le DX}|M(u)|=o_{\delta,D}(X)$ give $o_{\delta,D}(X^{-2})=o_{\delta,D}(t)$. Taking $t\downarrow0$ first, then $\delta\downarrow0$ and $D\uparrow\infty$, proves the estimate for $-F'(t)$. [Prime number theorem in Möbius form, Theorem 58](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/) · [The corresponding undifferentiated sum](https://github.com/jacklarmer/open-math-agents/blob/4c0bcbf05229dcc97d97d8895523310740332b44/research/unitary-partitions/IndividualCoefficientRefinement.md)

Let $L(t)=\log G(e^{-t})$ and $\mu_t=-L'(t)$. For the unrestricted product $L_u(t)=\sum_{j\ge1}F(jt)/j$, so $-L_u'(t)=\sum_{j\ge1}(-F'(jt))$ by absolute convergence locally uniformly in $t>0$. If $r(v)=-F'(v)-2C_0v^{-3}$ then $v^2r(v)\to0$ as $v\downarrow0$ and $v^2r(v)$ is bounded on the entire positive axis by continuity and the global bound at infinity. Thus $|t^2r(jt)|\ll j^{-2}$, and dominated convergence gives $t^2\sum_j r(jt)\to0$. Since $C_0\zeta(3)=\zeta(2)$, the unrestricted mean is $2\zeta(2)t^{-3}+o(t^{-2})$. For the distinct-color product $L_d(t)=L_u(t)-L_u(2t)$, giving $\mu_d(t)=\mu_u(t)-2\mu_u(2t)$. In either case this proves

$$
\mu_t=2At^{-3}+o(t^{-2}).
$$

## Applying the lattice local limit theorem

For the tilted law $\Pr_t(J=k)=a_k e^{-tk-L(t)}$, the variance satisfies $\sigma_t^2=L''(t)\sim6At^{-4}$. Uniformly in integers $k$, with $y=(k-\mu_t)/\sigma_t$, its local limit theorem gives

$$
\sigma_t\Pr_t(J=k)=\frac{e^{-y^2/2}}{\sqrt{2\pi}}+O(t).
$$

Both statements apply to the original products with all colors included. [Variance and uniform lattice local limit theorem](https://github.com/jacklarmer/open-math-agents/blob/a09ce13a5e016f5c0b52a8c353c0c7beb7a8dfe8/research/unitary-partitions/RelativeSaddle.md)

At $t=\tau$, the identity $2A\tau^{-3}=n$ gives $n-\mu_\tau=o(\tau^{-2})=o(\sigma_\tau)$. Therefore $\Pr_\tau(J=n)\sim1/(\sqrt{2\pi}\sigma_\tau)$. Multiplying by $G(e^{-\tau})e^{n\tau}$ yields first the equivalent with denominator $\sqrt{2\pi L''(\tau)}$. Substituting $\sigma_\tau\sim\sqrt{6A}\tau^{-2}$ gives the stated prefactor and completes the proof.

## A finite product for direct evaluation

For large $n$, put $M=\lceil 6\tau^{-1}\log(1/\tau)\rceil$ and let $G_{\le M}$ be the product in the table restricted to $1\le m\le M$. Then

$$
a_n\sim \frac{(2A)^{2/3}}{\sqrt{12\pi A}}\, n^{-2/3}
\,G_{\le M}(e^{-\tau})e^{n\tau}.
$$

This expression involves $O(n^{1/3}\log n)$ factors. Indeed, for every $m>M$ and all large $n$ one has $e^{-m\tau}\le1/2$. Both $-\log(1-x)$ and $\log(1+x)$ lie between $0$ and $2x$ for $0\le x\le1/2$, so the omitted logarithm satisfies

$$
0\le \log \frac{G(e^{-\tau})}{G_{\le M}(e^{-\tau})}
\le 2\sum_{m>M}w(m)e^{-m\tau}
\le 2e^{-M\tau/2}F(\tau/2)
=O(\tau).
$$

Here $F(v)\ll v^{-2}$ follows by integrating the bound $-F'(u)\ll u^{-3}$ from $v$ to infinity, and $e^{-M\tau/2}\le\tau^3$. The ratio of the full and truncated products is therefore $1+O(\tau)$, which proves the finite-product equivalent.
