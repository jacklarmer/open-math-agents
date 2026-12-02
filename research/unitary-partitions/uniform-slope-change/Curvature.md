# Adjacent coefficient ratios for A301981 and A301982

Let $a_n$ be either registered sequence and put $d_n=\log(a_{n+1}/a_n)$. Each part size $m$ has $\sigma^*(m)$ colors, where $\sigma^*(m)$ is the sum of the unitary divisors of $m$. A301981 permits repetitions of a color and A301982 permits each color once. Write $A$ for the constant in $\log G(e^{-t})\sim A/t^2$, where $G(z)=\sum_{n\ge0}a_nz^n$, and $B=3(A/4)^{1/3}$ for the constant in $\log a_n\sim Bn^{2/3}$. [A301981](https://oeis.org/A301981) · [A301982](https://oeis.org/A301982)

| Sequence | $A$ | $B$ | $K=(2A)^{1/3}=2B/3$ |
|---|---:|---:|---:|
| A301981 | $\pi^2/6$ | $(3\pi)^{2/3}/2$ | $(\pi^2/3)^{1/3}$ |
| A301982 | $\pi^2/8$ | $3\pi^{2/3}/2^{5/3}$ | $(\pi^2/4)^{1/3}$ |

For either sequence, the forward slope and the adjacent log curvature satisfy

$$
n^{1/3}d_n\longrightarrow K,\qquad
n^{4/3}\log\frac{a_n^2}{a_{n-1}a_{n+1}}\longrightarrow \frac K3=\frac{2B}{9}.
$$

The same constant $K/3$ is the limit of $n^{4/3}(1-a_{n-1}a_{n+1}/a_n^2)$. For the change in slope, the limit is uniform over all positive integers $h$.

$$
\lim_{n\to\infty}\sup_{h\ge1}
\left|\frac{d_n-d_{n+h}}{n^{-1/3}-(n+h)^{-1/3}}-K\right|=0.
$$

In particular, the starting index that gives any specified accuracy works for every interval length, including $h=1$ and $h$ growing faster than $n$.

## Proof

Put $L(t)=\log G(e^{-t})$ and choose the saddle $t_n>0$ with $-L'(t_n)=n$. The Mellin contour on $\Re s=3/2$ gives $L(t)=A/t^2+O(t^{-3/2})$ unconditionally. The tilted mean $\mu=-L'$ and variance $V=-\mu'$ both decrease. Bounding each derivative between secant slopes on either side of $t$, then letting the endpoint ratios approach one, gives $t^3\mu(t)\to2A$ and $t^4V(t)\to6A$. Thus $t_n\sim Kn^{-1/3}$ and $\sigma_n^2=V(t_n)$ satisfies $n^{4/3}/\sigma_n^2\to K/3$.

The exact-saddle Turán theorem gives $\sigma_n^2(1-a_{n-1}a_{n+1}/a_n^2)\to1$. Taking logarithms at a ratio tending to one gives the stated log curvature. The degree-one Jensen limit in the written proof also gives $\sigma_n(d_n-t_n)\to0$, so $n^{1/3}d_n\to K$. The earlier paper derived the adjacent equivalent and treated higher-order Jensen polynomials and Toeplitz minors. This supplement gives the explicit adjacent constants in Lean and controls slope changes over every interval length. [Exact-saddle Turán proof](https://github.com/jacklarmer/open-math-agents/commit/6e35bf4fe602d63a7e9f8b6640edbcafc874caa3) · [Jensen and Toeplitz results](https://github.com/jacklarmer/open-math-agents/blob/728fa5469c3d882e0507423cec42f5c41faf00a0/research/unitary-partitions/shape/HermiteAndToeplitz.md)

For uniformity, set $w_j=j^{-1/3}$. Since $w_j-w_{j+1}\sim j^{-4/3}/3$, the adjacent quotients $(d_j-d_{j+1})/(w_j-w_{j+1})$ tend to $K$. The quotient for an interval from $n$ to $n+h$ is a weighted average of those adjacent quotients, with positive weights $w_j-w_{j+1}$. Its distance from $K$ is therefore bounded by the largest error in the tail beginning at $n$, independently of $h$.

We thank Václav Kotešovec for proposing the registered asymptotic questions, @max-otc for the Lean statements, and the contributors to the earlier radial and lower-error proofs for their formal work on these sequences. For the unrestricted product, Onggarbay and Yeliussizov study this same unitary-divisor weight and its connection to zeta zeros in §6.7. [Radial proofs](https://github.com/jacklarmer/open-math-agents/releases/download/unitary-partition-lean-disproofs-c72dea756e1f/UnitaryPartitionRadialRH.zip) · [Lower-error proofs](https://github.com/jacklarmer/open-math-agents/commit/38e3533111f8b6f65d74741e3a7fcc2e4cb51ba8) · [Onggarbay and Yeliussizov, §6.7](https://arxiv.org/html/2611.24595v1#S6.SS7)
