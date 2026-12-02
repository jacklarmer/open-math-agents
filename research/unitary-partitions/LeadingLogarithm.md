# Leading logarithmic growth for A301981 and A301982

Write $a(n)$ for either weighted-partition sequence. For every positive part size $m$, the number of colors is $w(m)=\sigma^*(m)$, the sum of the unitary divisors of $m$. A301981 allows each color at each size to repeat. A301982 allows each color at each size once. Then

$$
\lim_{n\to\infty}\frac{\log a(n)}{n^{2/3}}=3(A/4)^{1/3},\qquad
A=\begin{cases}\zeta(2)&\text{for A301981},\\[2pt]
3\zeta(2)/4&\text{for A301982}.
\end{cases}
$$

More precisely, $\log a(n)=3(A/4)^{1/3}n^{2/3}+O(n^{1/3})$. Thus the $n^{2/3}$ terms in Václav Kotešovec's proposed equivalents give the correct leading logarithms for the individual coefficients. Both estimates apply when a color is restricted to one use. [A301981](https://oeis.org/A301981) · [A301982](https://oeis.org/A301982) · [Unitary divisor sum](https://oeis.org/A034448)

## The generating function on the positive real axis

Let $F(t)=\sum_{m\ge1}w(m)e^{-mt}$ for $t>0$. Express a unitary divisor as the first coordinate in a pair of coprime positive integers whose product is $m$. Möbius inversion of the coprimality condition gives

$$
t^2F(t)=\sum_{k,b\ge1}\frac{\mu(k)}{k^3 b^2}\,H(tk^2b),
\qquad H(x)=x^2\sum_{a\ge1}a e^{-ax}
=\left(\frac{x}{2\sinh(x/2)}\right)^2 .
$$

Here $0<H(x)\le1$ and $H(x)\to1$ as $x\downarrow0$. The summable majorant $1/(k^3 b^2)$ justifies the rearrangement and the limit. Consequently $t^2F(t)\to\zeta(2)/\zeta(3)$ and $t^2F(t)$ is bounded on the whole positive axis.

Let $L(t)=\log\sum_{n\ge0}a(n)e^{-nt}$, using subscripts $u,d$ for unrestricted and distinct colors. Expanding the logarithms of the products gives $L_u(t)=\sum_{j\ge1}F(jt)/j$ and $L_d(t)=L_u(t)-L_u(2t)$. Dominated convergence in the first series uses a constant times $j^{-3}$. This proves $t^2L(t)\to A$ in both cases.

## Recovering an individual coefficient

Reserve one color at every part size, and let $c_j$ count size-$j$ partitions using only the other colors. Set $T(t)=\sum_{j\ge0}c_j e^{-tj}$. Removing the reserved colors changes the logarithm by at most the uncolored unrestricted-partition logarithm

$$
\sum_{m\ge1}-\log(1-e^{-tm})
=\sum_{l\ge1}\frac{1}{l(e^{tl}-1)}
\le\frac{\zeta(2)}{t}.
$$

It follows that $\log T(t)\sim A/t^2$. For each $j<N$, adding a single reserved part of size $N-j$ sends each partition counted by $c_j$ to one counted by $a(N)$. The reserved part determines $j$ and recovers the input after removal, so $a(N)\ge\sum_{j<N}c_j$.

For completeness, consider the probability distribution $\Pr_t(J=j)=c_j e^{-tj}/T(t)$, and put $x=2A/t^3$. Fix $0<\eta<1$. For $0<u<1$, exponential Markov bounds give

$$
\Pr_t(J\ge(1+\eta)x)\le e^{-ut(1+\eta)x}\frac{T((1-u)t)}{T(t)},\qquad
\Pr_t(J\le(1-\eta)x)\le e^{ut(1-\eta)x}\frac{T((1+u)t)}{T(t)} .
$$

After multiplying their logarithms by $t^2/A$, the right sides have limiting exponents $(1-u)^{-2}-1-2u(1+\eta)$ and $(1+u)^{-2}-1+2u(1-\eta)$. Both vanish at $u=0$ and have derivative $-2\eta$ there. Fixing a sufficiently small $u>0$ makes both strictly negative. The interval $(1-\eta)x<J<(1+\eta)x$ therefore has probability tending to one.

For integer $N\to\infty$, take $t=(2A(1+\eta)/N)^{1/3}$, so the upper endpoint is exactly $N$. The injection and the mass of this open interval give

$$
\log a(N)\ge\log T(t)+t(1-\eta)x+o(1).
$$

Dividing by $N^{2/3}$ gives a lower limit at least $A(3-2\eta)/(2A(1+\eta))^{2/3}$. Sending $\eta\downarrow0$ yields $3(A/4)^{1/3}$. For the upper bound, $\log a(N)\le L(t)+Nt$ at $t=(2A/N)^{1/3}$ gives the same upper limit. This proves the pointwise formula.

## An unconditional bound on the error

Write $S(v)=\sum_{b\ge1}(H(vb)-1)/b^2$, so $|S(v)|\le\zeta(2)$ for all $v>0$. Its small-$v$ approximation has a linear term with a constant coefficient. Indeed,

$$
f(x)=\frac{H(x)-1}{x^2}
=\frac{e^x}{(e^x-1)^2}-\frac1{x^2}
=\frac{d}{dx}\left(\frac1x-\frac1{e^x-1}\right).
$$

The antiderivative in parentheses tends to $1/2$ at zero and to $0$ at infinity. The function $f$ extends analytically across zero and $f'(x)=O(x^{-3})$ at infinity. Thus $\int_0^\infty f(x)\,dx=-1/2$ and $\int_0^\infty|f'(x)|\,dx<\infty$. On each interval $[(b-1)v,bv]$, replacing $f$ by its right endpoint value introduces an integrated error at most $v\int_{(b-1)v}^{bv}|f'|$. Hence

$$
S(v)=v^2\sum_{b\ge1} f(vb)=-v/2+O(v^2).
$$

The partial sums $\sum_{k\le X}\mu(k)/k$ are uniformly bounded for $X\ge1$. In fact, $\sum_{k\le X}\mu(k)\lfloor X/k\rfloor=1$ by divisor summation, and replacing the floors by $X/k$ has total absolute error at most $\lfloor X\rfloor$. Set $X=t^{-1/2}$ with $0<t\le1$. In the Möbius formula the error $t^2F(t)-\zeta(2)/\zeta(3)$ is $\sum_{k\ge1}\mu(k)S(tk^2)/k^3$. Up to $X$, the linear term contributes $O(t)$ by the bounded partial sum, and the remainder contributes $O(t^2\sum_{k\le X} k)=O(t)$. Above $X$, boundedness of $S$ contributes $O(\sum_{k>X}k^{-3})=O(t)$. This proves $F(t)=\zeta(2)/(\zeta(3)t^2)+O(1/t)$. The same error bound holds for $t\ge1$ by the uniform bound for $t^2F(t)$.

Summing the errors for $F(jt)/j$ costs $O(t^{-1}\sum_{j\ge1}j^{-2})=O(t^{-1})$. The identity for $L_d$, and the cost of reserving colors, now give

$$
L(t)=A/t^2+O(t^{-1}),\qquad K(t):=\log T(t)=A/t^2+O(t^{-1}).
$$

Under the probability distribution above write $\mu(t)=\mathbb E_t J=-K'(t)$ and $V(t)=\operatorname{Var}_t J=K''(t)$. These derivatives exist for all $t>0$ by absolute exponential convergence on compact subintervals. For each color at size $m$, the unrestricted variance contribution is $m^2e^{-mt}/(1-e^{-mt})^2$ and the distinct variance contribution is $m^2e^{-mt}/(1+e^{-mt})^2$. Deleting a color removes its contribution. Thus $V(t)\le L_u''(t)=\sum_{j\ge1}j F''(jt)\ll t^{-4}$. Indeed, $m^2e^{-um}\ll u^{-2}e^{-um/2}$ and $F(u/2)\ll u^{-2}$ give $F''(u)\ll u^{-4}$.

Also $\mu(t)\sim2A/t^3$. To check this without differentiating the error bound, use convexity of $K$. For fixed $0<h<1$,

$$
\frac{K(t)-K((1+h)t)}{ht}\le\mu(t)\le
\frac{K((1-h)t)-K(t)}{ht}.
$$

Multiply by $t^3$, take lower and upper limits as $t\downarrow0$, and then send $h\downarrow0$. The two outer limits tend to $2A$. Continuity and the limits $\mu(0+)=\infty$, $\mu(+\infty)=0$ give a $t_N>0$ with $\mu(t_N)=N-DN^{2/3}$ for all sufficiently large $N$ and any fixed $D>0$. In particular $t_N\sim(2A/N)^{1/3}$. Hence $V(t_N)\le C N^{4/3}$ eventually, where $C$ can be chosen independently of the fixed $D$ by the preceding asymptotic and the uniform variance bound.

Choose $D$ with $C/D^2<1/2$. Chebyshev's inequality gives probability at least $1/2$ to $N-2DN^{2/3}<J<N$. Applying the reserved-color injection at $t=t_N$ yields

$$
\log a(N)\ge K(t)+t(N-2DN^{2/3})-\log2
\ge A/t^2+tN-O(N^{1/3}).
$$

For every $t>0$, the function $A/t^2+tN$ is bounded below by its minimum $3(A/4)^{1/3}N^{2/3}$. For the matching upper bound, evaluate $L(t)+Nt$ at its leading-order minimizer $t=(2A/N)^{1/3}$, using the radial error estimate above. Together these establish the asserted error bound for each individual coefficient.
