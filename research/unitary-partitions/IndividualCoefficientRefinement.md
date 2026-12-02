# A smaller error for the individual coefficients of A301981 and A301982

Let $w(m)=\sum_{d\mid m,\ (d,m/d)=1}d$. For $0<z<1$, define
$$
G_u(z)=\prod_{m\ge1}(1-z^m)^{-w(m)},\qquad G_d(z)=\prod_{m\ge1}(1+z^m)^{w(m)}.
$$
Their coefficients $a(n)=[z^n]G(z)$ are A301981 and A301982, respectively. Set $L(t)=\log G(e^{-t})$ and take $A=\zeta(2)$ for the unrestricted product or $A=3\zeta(2)/4$ for the distinct-color product. Then
$$
\log a(n)=3(A/4)^{1/3}n^{2/3}+o(n^{1/3}).
$$
In fact, in either case the positive-real saddle gives the logarithm of the individual coefficient to within $O(\log n)$:
$$
0\le \inf_{t>0}\{L(t)+nt\}-\log a(n)\ll\log n\qquad(n\ge2).
$$
This is a written argument. The leading constants agree with the exponential terms in Václav Kotešovec’s original conjectures. [A301981](https://oeis.org/A301981) · [A301982](https://oeis.org/A301982)

## A radial estimate from the prime number theorem

Write $F(t)=\sum_{m\ge1}w(m)e^{-tm}$, $H(x)=(x/(2\sinh(x/2)))^2$, and $S(v)=\sum_{b\ge1}(H(vb)-1)/b^2$. Möbius inversion of the coprimality condition gives
$$
t^2F(t)-\frac{\zeta(2)}{\zeta(3)}=\sum_{k\ge1}\frac{\mu(k)}{k^3}S(tk^2).
$$
Indeed the summands before summing over $b$ are $\mu(k)H(tk^2b)/(k^3b^2)$, from $H(x)=x^2\sum_{a\ge1}a e^{-ax}$. They are absolutely bounded by $k^{-3}b^{-2}$, which also gives $F(t)\ll t^{-2}$ for all $t>0$.

We have $|S(v)|\le\zeta(2)$ and $S(v)=-v/2+O(v^2)$ for $0<v\le1$. For the latter, put $f(x)=(H(x)-1)/x^2$. It is the derivative of $1/x-1/(e^x-1)$, whose limits at zero and infinity are $1/2$ and $0$. The removable singularity of $f$ at zero and the bound $f'(x)=O(x^{-3})$ at infinity imply $\int_0^\infty|f'|<\infty$. Comparing $v\sum_b f(vb)$ with the integral on successive intervals of length $v$ incurs error at most $v\int|f'|$. Thus $v^2\sum_b f(vb)=-v/2+O(v^2)$. Also $S$ is continuously differentiable on compact subintervals of $(0,\infty)$ since the terms involving $H(vb)$ and their derivatives have exponentially decreasing tails there.

Use the classical prime number theorem in its two Möbius forms, $\sum_{k\le y}\mu(k)/k=o(1)$ and $M(y)=\sum_{k\le y}\mu(k)=o(y)$. [Tao, Theorem 58](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/) · [Tao, *A remark on partial sums involving the Möbius function*](https://arxiv.org/abs/0908.4323)

Fix $0<\varepsilon<1<R$, let $X=t^{-1/2}$, and divide the Möbius sum into three ranges. Up to $\varepsilon X$ the linear term is $-(t/2)\sum_{k\le\varepsilon X}\mu(k)/k=o(t)$. The remaining terms there have absolute sum at most $O(t^2\sum_{k\le\varepsilon X} k)=O(\varepsilon^2t)$ for $t$ sufficiently small. Above $RX$ the absolute sum is $O(t/R^2)$. On the middle interval write the weight as $X^{-3}g(k/X)$ with $g(y)=y^{-3}S(y^2)$. Both $g$ and $g'$ are bounded on $[\varepsilon,R]$. Since $\sup_{\varepsilon X\le u\le RX}|M(u)|=o_{\varepsilon,R}(X)$, partial summation bounds the middle contribution by $o_{\varepsilon,R}(X^{-2})=o_{\varepsilon,R}(t)$. Taking $t\downarrow0$, then $\varepsilon\downarrow0$ and $R\uparrow\infty$, proves
$$
F(t)=\frac{\zeta(2)}{\zeta(3)t^2}+o(1/t).
$$
The error is bounded by $C/t$ on the entire positive axis, by the new limit near zero, continuity on compact intervals, and the global $F(t)\ll t^{-2}$ bound at infinity. In $L_u(t)=\sum_{j\ge1}F(jt)/j$, multiply the errors by $t$ and use the summable majorant $C/j^2$. The identity $L_d(t)=L_u(t)-L_u(2t)$ then gives $L(t)=A/t^2+o(1/t)$ for both products.

## Extracting a coefficient near the mean

For the unrestricted product reserve one color at size 1. For the distinct-color product reserve one color at each size $1,2,4,\ldots$. There is exactly one partition of each nonnegative integer using only the reserved colors, by repeated ones or by binary expansion. If $c_j$ counts partitions with the remaining colors, then $a(n)=\sum_{j\le n}c_j$. In particular both sequences are nondecreasing. Write
$$
T(t)=\sum_j c_j e^{-tj}=(1-e^{-t})G(e^{-t}),\qquad K(t)=\log T(t).
$$
At each size $m$ let $w'(m)$ denote the remaining color count. We have $w(m)-1\le w'(m)\le w(m)$ and $w(m)\ge m$, since $m$ is a unitary divisor of itself.

Under the law $\Pr_t(J=j)=c_j e^{-tj}/T(t)$, the variable $J$ is the sum of independent variables $mY$, one per remaining color of size $m$. For $q=e^{-tm}$, the unrestricted multiplicity has $\Pr(Y=h)=(1-q)q^h$ for $h\ge0$. The distinct multiplicity has $\Pr(Y=1)=q/(1+q)$ and $\Pr(Y=0)=1/(1+q)$. The expected sum is finite at every $t>0$ by exponential convergence. Multiplication of their probability generating functions gives the stated law. Consequently $\mathbb E_t J=-K'(t)$ and $\sigma_t^2=\operatorname{Var}_t J=K''(t)$. Differentiation on compact subintervals of $(0,\infty)$ follows from exponential convergence.

For sufficiently small $t>0$ the moments satisfy
$$
c t^{-4}\le \sigma_t^2\le C t^{-4},\qquad
\rho_t:=\sum_{\text{colors}}m^3\mathbb E|Y-\mathbb E Y|^3\le C t^{-5}.
$$
Indeed each variance is at most $q/(1-q)^2=\sum_{j\ge1}j q^j$. For both laws $\mathbb E|Y-\mathbb E Y|^3\le 8\mathbb E Y^3\ll q/(1-q)^3\ll\sum_{j\ge1}j^2q^j$, using the geometric third moment $q(1+4q+q^2)/(1-q)^3$ and the Bernoulli third moment $q/(1+q)$. For $r=2,3$, the bound $m^r e^{-um}\ll_r u^{-r}e^{-um/2}$ gives $\sum_m w(m)m^r e^{-um}\ll_r u^{-r-2}$. Summing at $u=jt$ gives both upper bounds since $\sum_j j^{-3}<\infty$. For the lower bound take $1/t\le m\le2/t$. Each retained color then contributes at least a constant times $m^2$, since $q\in[e^{-2},e^{-1}]$. There are at least $m-1$ retained colors at that size, giving $\sigma_t^2\gg t^{-4}$.

The Berry–Esseen inequality gives a uniform bound $C\rho_t/\sigma_t^3\le C_0t$ for the distance between the distribution functions of $(J-\mathbb E_t J)/\sigma_t$ and the standard normal. To justify it for the countably many colors, first apply the finite independent-summands inequality through size $m\le M$. The centered partial sums converge in $L^2$ and their variances converge to $\sigma_t^2>0$. The distribution bounds therefore pass to the limit at all continuity points, and then at every point by right continuity of the limiting distribution function and continuity of the normal distribution function. Chen and Shao’s Theorem 2.1 implies the finite bound with absolute constant 4.1, since both truncated terms there are bounded in sum by the full third absolute moment of each standardized summand. [Chen and Shao, *A non-uniform Berry–Esseen bound via Stein’s method*, Theorem 2.1](https://doi.org/10.1007/PL00008782)

Choose $t=t_n$ so that $-K'(t)=n$. Such a $t$ exists for each positive $n$. The mean is continuous and tends to zero as $t\to\infty$. At zero, $K(t)\sim A/t^2$, and its convexity bounds $-K'(t)$ between $[K(t)-K((1+h)t)]/(ht)$ and $[K((1-h)t)-K(t)]/(ht)$ for $0<h<1$. Taking $t\downarrow0$ and then $h\downarrow0$ gives $-K'(t)\sim 2A/t^3$, so $t_n\sim(2A/n)^{1/3}$.

At this mean, take the interval $n-D/t<J\le n$, with $D$ a fixed large constant. Its standardized length is $h_t=D/(t\sigma_t)$, which lies between $c_1Dt$ and $C_1Dt$. For small $t$, $h_t\le1$, so the standard normal gives $(-h_t,0]$ probability at least $\phi(1)c_1Dt$, where $\phi$ is its density. The two distribution-function errors cost at most $2C_0t$. Fix $D$ large enough to leave probability at least $c_2t$. Using the cumulative identity above,
$$
\log a(n)\ge K(t_n)+nt_n-D+\log(c_2t_n)
\ge L(t_n)+nt_n-O(\log n).
$$
Here $K(t_n)-L(t_n)=\log(1-e^{-t_n})=\log t_n+O(t_n)$. Positivity of the coefficients gives $\log a(n)\le L(s)+ns$ for every $s>0$, proving the logarithmic saddle estimate.

Finally, $L(t_n)+nt_n=A/t_n^2+nt_n+o(n^{1/3})$, and $A/s^2+ns$ has global minimum $3(A/4)^{1/3}n^{2/3}$. This gives the claimed lower bound. Evaluating the upper bound at $s=(2A/n)^{1/3}$ gives the same leading term with error $o(n^{1/3})$.
