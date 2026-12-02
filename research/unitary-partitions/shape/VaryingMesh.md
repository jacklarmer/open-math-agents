# A uniform formula for equally spaced Toeplitz minors

Let $a_n$ be A301981 or A301982 and put $a_k=0$ when $k<0$. For its generating function $G$, let $t_n>0$ solve $-L'(t_n)=n$ for $L(t)=\log G(e^{-t})$ and put $\sigma_n^2=L''(t_n)$. For each fixed $d\ge2$, define

$$
D_d(n,h)=\det(a_{n+(i-j)h})_{0\le i,j<d},\qquad
F_d(y)=\prod_{j=1}^{d-1}(1-e^{-j y^2})^{d-j}.
$$

**Theorem.** Uniformly over every positive integer step $h$,

$$
\sup_{h\ge1}\left|\frac{D_d(n,h)}{a_n^d F_d(h/\sigma_n)}-1\right|\longrightarrow0.
$$

For $d=2$ this gives the relative Turán gap $1-a_{n-h}a_{n+h}/a_n^2$ at all spacings. It is asymptotic to $h^2/\sigma_n^2$ when $h=o(\sigma_n)$, tends to $1-e^{-y^2}$ when $h/\sigma_n\to y>0$ finite, and tends to one when $h/\sigma_n\to\infty$. The case $h=1$ recovers the adjacent-coefficient formula. In every fixed order $d$, the determinants are positive for all $h\ge1$ once $n$ is sufficiently large. [Fixed offsets, variance scale, and prior work](HermiteAndToeplitz.md)

## Proof

Use the centered characteristic function at the exact saddle from the linked paper, writing $\sigma=\sigma_n$,
$f_n(v)=\phi_{t_n}(v/\sigma)\mathbf1_{\{|v|\le\pi\sigma\}}$, $g(v)=e^{-v^2/2}$ and $I_n=\int_{\mathbb R}f_n$. For every fixed $k\ge0$ we have $\int(1+|v|^k)|f_n-g|\to0$, and $I_n\to\sqrt{2\pi}$. With $y=h/\sigma$, Fourier inversion gives the exact matrix after extracting the row and column tilt factors (their product is one),

$$
\frac{D_d(n,h)}{a_n^d}=\det\left(\frac{\int f_n(v)e^{-i(i'-j')y v}\,dv}{I_n}\right)_{0\le i',j'<d}.
$$

This inversion also gives zero when $n+(i'-j')h<0$, because the tilted law is supported on nonnegative integers. For all real frequencies, the normalized Fourier transforms of $f_n$ converge uniformly in absolute error to that of the standard normal. Indeed the Fourier transform of the difference is bounded by its $L^1$ norm. The entries in the determinant are uniformly bounded, so for fixed $d$ the determinant differs from $\det(e^{-(i'-j')^2 y^2/2})$ by $o(1)$ uniformly in $h$.

The Gaussian determinant equals $F_d(y)$. With $q=e^{-y^2}\in(0,1)$, extract the factors $q^{i'^2/2}$ and $q^{j'^2/2}$ from the rows and columns. The remaining Vandermonde determinant has nodes $q^{-j'}$. Each difference for $i'<j'$ is $q^{-j'}(1-q^{j'-i'})$. The extracted powers cancel because $\sum_{i'=0}^{d-1}i'^2=\sum_{0\le i'<j'<d}j'$. For $y\ge\delta>0$, $F_d(y)\ge F_d(\delta)>0$, giving the required relative estimate on that range.

For any positive sequence $y=h/\sigma\to0$, use the same determinant-of-integrals identity as for fixed offsets. Set $p=d(d-1)$ and $H_d=\prod_{j=0}^{d-1}j!$. Then

$$
\frac{D_d(n,h)}{a_n^d y^p}
=\frac{1}{d!I_n^d}
\int_{\mathbb R^d}\prod_{k<\ell}
\left|\frac{e^{iyv_\ell}-e^{iyv_k}}{y}\right|^2
\prod_{\ell=1}^d f_n(v_\ell)\,d\boldsymbol v
\longrightarrow H_d.
$$

Every squared difference is bounded by $|v_\ell-v_k|^2$ and tends to that bound. Weighted $L^1$ convergence in each variable allows replacing the product of $f_n$ by the product of $g$ under the integral. Gaussian dominated convergence and the Hermite norm calculation in the linked paper give the limit. Also $F_d(y)/y^p\to\prod_{j=1}^{d-1}j^{d-j}=H_d$. The ratio therefore tends to one for every sequence with $y\to0$. If uniform convergence failed, a sequence of violating spacings would have a subsequence with $y\to0$ or one with $y$ bounded below. Both cases have been proved.
