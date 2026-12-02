# Opposite signs of the quarter-power errors in A301981 and A301982

Let $a_n$ be either weighted-partition sequence. Set $A=\zeta(2)$ for A301981 and $A=3\zeta(2)/4$ for A301982, and set $B=3(A/4)^{1/3}$. There are constants $c_+,c_->0$ such that

$$
\log a_n-Bn^{2/3}\ge c_+n^{1/4}\quad\text{for infinitely many }n,\qquad
\log a_n-Bn^{2/3}\le -c_-n^{1/4}\quad\text{for infinitely many }n .
$$

The theorem uses the specific leading coefficient in the original OEIS formula. The companion proof gives a uniform absolute error $O(n^{1/3})$. The two-sided quarter-power result below is a written deduction from the Mellin identity and the certified nonreal zero used in the Lean disproofs. [Leading term and upper error](https://github.com/jacklarmer/open-math-agents/blob/70995272187aa05e8b07d08b6916ea395d540cee/research/unitary-partitions/LeadingLogarithm.md) · [Lean sources and earlier endpoint proof](https://github.com/jacklarmer/open-math-agents/releases/tag/unitary-partition-lean-disproofs-c72dea756e1f)

## The Mellin transform

Put $q=3/4$, $L(t)=\log\sum_{n\ge0}a_ne^{-nt}$ and $R(t)=L(t)-A/t^2$. For $\Re s>3$ the transform of $R$ on $(0,1)$ is

$$
F(s)=\int_0^1R(t)t^{s-1}\,dt
=\frac{P(s)}{D(s)}-\frac{A}{s-2}-\int_1^\infty L(t)t^{s-1}\,dt ,
$$

where $D(s)=\zeta(2s-1)$ and $P(s)=\Gamma(s)\zeta(s+1)\zeta(s)\zeta(s-1)$ in the unrestricted case. Multiply $P$ by $1-2^{-s}$ in the distinct case. The final integral is entire by exponential decay, so the right side gives a meromorphic continuation. At $s=2$ the residue of $P/D$ is respectively $\zeta(2)$ or $3\zeta(2)/4$. At $s=1$ the quotient $\zeta(s)/\zeta(2s-1)$ tends to $2$ and the other factors are regular. There are no other real singularities on $[q,\infty)$ because $\zeta(x)>0$ for $x>1$ and $\zeta(x)<0$ for $0<x<1$, the latter by the alternating eta series.

The certified zero argument supplies a nonreal $s_0$ with $q\le\sigma:=\Re s_0<1$, $D(s_0)=0$ and $P(s_0)\ne0$. Thus $F$ has a pole of positive order there. The construction starts with a certified critical-line zero and ends once successive midpoints with 1 enter its punctured zero-free neighborhood. It does not require the Riemann hypothesis or a simple zeta zero. [Endpoint argument and nonvanishing details](https://github.com/jacklarmer/open-math-agents/releases/download/unitary-partition-lean-disproofs-c72dea756e1f/QuarterPowerBoundary.md) · [Thomas Lince's critical-line certificate](https://github.com/teal-sea/zeta-lab/tree/a401821c9608526425f3d4cf7ff8e59bc37e1c79/hunts/hardy_first_zero)

## A nonreal pole forces both signs on the real axis

Fix either sign $e=1$ or $e=-1$. Suppose $\limsup_{t\downarrow0}t^q eR(t)\le0$. Given $\epsilon>0$, choose $0<c<1$ so that $g(t)=\epsilon t^{-q}-eR(t)\ge0$ throughout $(0,c)$. Its Mellin integral $G(s)=\int_0^c g(t)t^{s-1}\,dt$, initially absolutely convergent for $\Re s>3$, continues as

$$
G(s)=\frac{\epsilon c^{s-q}}{s-q}-e F(s)+e\int_c^1 R(t)t^{s-1}\,dt .
$$

It is regular at every real $x>q$. Nonnegativity implies that the integral converges there. To see this, suppose its real abscissa of convergence $\alpha$ exceeds $q$. At every real $a>\alpha$ all derivatives under the integral exist. The Taylor coefficients for $G(a-z)$ are $\int_0^c g(t)t^{a-1}(-\log t)^j\,dt/j!$, all nonnegative. The continuation is holomorphic on some disk about $\alpha$. Choose $a>\alpha$ so close to $\alpha$ that a disk about $a$ inside this disk reaches strictly to the left of $\alpha$. At a real point there the Taylor series converges. Monotone convergence of the exponential series then gives convergence of the original integral at that point, a contradiction. If the integral already converges for every real argument there is nothing more to prove.

The integral thus represents the continuation on $\Re s>q$, with $|G(s)|\le G(\Re s)$. If $\sigma>q$, the integral is holomorphic at $s_0$, contrary to the pole in the displayed continuation. If $\sigma=q$, for real $h\downarrow0$ we have

$$
h|G(s_0+h)|\le hG(q+h)\longrightarrow\epsilon ,
$$

because $F$ and the cutoff integral are regular at the real point $q$. At $s_0$ the other terms are holomorphic, so $G$ has the pole of $-eF$. A simple pole gives $\lim h|G(s_0+h)|=|\operatorname{Res}_{s_0}F|>0$. A higher-order pole makes this limit infinite. Taking $\epsilon$ smaller than the nonzero residue magnitude in the first case gives a contradiction in both cases. We have proved $\limsup_{t\downarrow0}t^q eR(t)>0$ separately for each sign.

## Transfer to individual coefficients

All coefficients $a_n$ are positive since each positive size has at least one available color. Write $E_n=\log a_n-Bn^{2/3}$. If $\limsup E_n/n^{1/4}\le0$, then for each $\eta>0$ we have $E_n\le\eta n^{1/4}$ eventually, and also $\log a_n\le2Bn^{2/3}$ eventually. For $n\le(4B/t)^3$ the exponent $Bn^{2/3}-tn$ is at most $A/t^2$. The perturbation adds at most $\eta(4B/t)^{3/4}$ for all sufficiently large $n$ below the cutoff. Above the cutoff the tail is bounded by $\sum_{n\ge0}e^{-tn/2}=O(1/t)$. The finite initial terms are bounded and the logarithm of the number of terms below the cutoff is $O(\log(1/t))$. It follows that $\limsup t^{3/4}R(t)\le\eta(4B)^{3/4}$ and sending $\eta$ to zero contradicts the positive radial excursions.

If instead $\liminf E_n/n^{1/4}\ge0$, let $m=\lceil (2B/(3t))^3\rceil$. Then $Bm^{2/3}-tm\ge A/t^2-t$. For each $\eta>0$, eventually $E_m\ge-\eta m^{1/4}$. The single term $a_m e^{-tm}$ yields $\liminf t^{3/4}R(t)\ge-\eta(2B/3)^{3/4}$. Sending $\eta$ to zero contradicts the negative excursions. Thus $\limsup E_n/n^{1/4}>0$ and $\liminf E_n/n^{1/4}<0$, as asserted.
