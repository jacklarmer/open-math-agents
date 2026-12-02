# A uniform Gaussian formula for arbitrary principal Toeplitz minors

Let $a_k$ be A301981 or A301982, with $a_k=0$ for $k<0$. Set $G(z)=\sum_{k\ge0} a_kz^k$ and $L(t)=\log G(e^{-t})$. At each positive integer $n$, choose the exact saddle $-L'(t_n)=n$ and write $\sigma_n^2=L''(t_n)$. For an increasing integer vector $r=(r_1,\ldots,r_d)$ let

$$
P_n(r)=\frac{\det(a_{n+r_i-r_j})_{i,j=1}^d}{a_n^d},
\qquad
K_n(r)=\det\!\left(\exp\!\left[-\frac{(r_i-r_j)^2}{2\sigma_n^2}\right]\right)_{i,j=1}^d.
$$

**Theorem.** For every fixed $d\ge2$,

$$
\sup_{r_1<\cdots<r_d,\ r_i\in\mathbb Z}
\left|\frac{P_n(r)}{K_n(r)}-1\right|\longrightarrow0
\quad(n\longrightarrow\infty).
$$

In particular, every principal minor of order $d$ centered at $n$ is strictly positive once $n$ is sufficiently large. The same threshold applies to arbitrarily unequal gaps and to matrices that contain entries with negative coefficient indices. For $r_i=ih$, the Gaussian determinant equals $\prod_{j=1}^{d-1}(1-e^{-j(h/\sigma_n)^2})^{d-j}$. [Equally spaced minors](https://github.com/jacklarmer/open-math-agents/blob/91439bd3368530d382c9ccaad015077fb8df7a55/research/unitary-partitions/shape/VaryingMesh.md)

## Fourier representation

Fix $t=t_n$ and give a nonnegative integer $J$ the distribution $\Pr(J=k)=a_ke^{-kt-L(t)}$. Set $\sigma=\sigma_n$, let $\phi_t$ be the characteristic function of $J-n$, and define

$$
f_n(v)=\phi_t(v/\sigma)\mathbf1_{\{|v|\le\pi\sigma\}},\qquad
I_n=\int_{\mathbb R}f_n(v)\,dv,\qquad
g(v)=(2\pi)^{-1/2}e^{-v^2/2}.
$$

For both products, the saddle estimates give $I_n\to\sqrt{2\pi}$ and, for every fixed integer $m\ge0$,

$$
\int_{\mathbb R}(1+|v|^m)\left|f_n(v)/I_n-g(v)\right|\,dv\ \longrightarrow\ 0.
$$

These weighted estimates include the large-frequency part of the inversion interval. [Proof of weighted Fourier convergence](https://github.com/jacklarmer/open-math-agents/blob/728fa5469c3d882e0507423cec42f5c41faf00a0/research/unitary-partitions/shape/HermiteAndToeplitz.md)

For every integer $k$, Fourier inversion gives

$$
\int_{\mathbb R} e^{-ikv/\sigma} f_n(v)/I_n\,dv
=e^{-kt} a_{n+k}/a_n.
$$

Indeed, the unnormalized inversion integral is $2\pi\sigma\Pr(J=n+k)$, including when $n+k<0$. In particular $I_n=2\pi\sigma\Pr(J=n)>0$. Set $x_i=r_i/\sigma$, $u_i(v)=e^{ix_i v}$ and $B_w(u,v)=\int\overline{u(s)}v(s)w(s)\,ds$. The determinant of $(B_{f_n/I_n}(u_i,u_j))$ is $P_n(r)$, because the row and column exponential factors cancel. Replacing the weight by $g$ gives $K_n(r)$. The latter is positive, since the exponentials at distinct nodes are linearly independent in $L^2(g\,dv)$. For example their derivatives at zero give an invertible Vandermonde matrix.

## Clusters and divided differences

Consider an arbitrary sequence $n\to\infty$ and a choice of $r$ at each $n$. After passing to a subsequence, each adjacent gap $x_{i+1}-x_i$ has a limit in $[0,\infty]$. Split at the gaps tending to infinity. Within each resulting cluster take its first node $c_n$ as center. The offsets $y_j=x_j-c_n$ converge to finite limits, with coincidences allowed. The distances between distinct cluster centers tend to infinity.

In a cluster with nodes indexed locally from $0$ through $s-1$, replace its functions by

$$
v_{n,k}(v)=e^{ic_n v}b_{n,k}(v),\qquad
b_{n,k}(v)=[y_0,\ldots,y_k]\,\bigl(y\mapsto e^{iyv}\bigr),
\qquad 0\le k<s .
$$

At each finite $n$ the nodes are distinct. These divided differences give an invertible triangular change of basis, since the coefficient of the last exponential in the $k$th divided difference is $\prod_{j<k}(y_k-y_j)^{-1}$. The same basis change multiplies both determinants by the same positive number, the squared modulus of its determinant. This remains true for the complex weight $f_n/I_n$.

Let $\Delta_k$ have barycentric coordinates $\lambda_0,\ldots,\lambda_k$ summing to one, with coordinate volume $1/k!$. The Genocchi–Hermite formula gives

$$
b_{n,k}(v)=(iv)^k\int_{\Delta_k}
       \exp\!\left(iv\sum_{j=0}^k\lambda_j y_j\right)\,d\lambda.
$$

For $k=0$ the integral denotes evaluation. Thus $|b_{n,k}(v)|\le |v|^k/k!$. Each $b_{n,k}$ tends pointwise to the function $b_k$ obtained by inserting the limiting nodes, even when several nodes coalesce. The Taylor expansion begins with $(iv)^k/k!$, so the functions $b_0,\ldots,b_{s-1}$ are linearly independent. Their Gaussian Gram matrix is positive definite, because a continuous linear combination that vanishes almost everywhere for the positive weight $g$ vanishes everywhere. [Carl de Boor, *Divided differences*, formula (52)](https://pages.cs.wisc.edu/~deboor/sat/papers/2/2.pdf#page=19)

Within one cluster the center phases cancel. Dominated convergence gives entrywise convergence of its Gaussian Gram matrix to the positive definite matrix just described. Between different clusters the integrand includes $e^{i(c'_n-c_n)v}$. After multiplication by $g$, the product of the two centered basis functions converges in $L^1$ by the polynomial bound. Its limiting product times $g$ has Fourier transform tending to zero at infinity by the Riemann–Lebesgue lemma. The Gaussian matrix in the new basis therefore converges to a block diagonal matrix with positive determinant.

For either cluster arrangement, the absolute difference between corresponding transformed entries for the two weights is bounded by

$$
\frac1{k!\ell!}\int_{\mathbb R}|v|^{k+\ell}\left|f_n(v)/I_n-g(v)\right|\,dv=o(1).
$$

Here $k+\ell\le2d-2$, independent of every gap. The two transformed determinants approach the same positive limit. Their ratio equals $P_n(r)/K_n(r)$ at each $n$. Every sequence of choices has a subsequence with limit one, which applied to a putative violating sequence proves uniform convergence.

The accompanying numerical checks compare exact integer minors with the Gaussian determinants for unequal gaps, close pairs beside separated clusters, and offsets crossing the support boundary. [Verification code](principal_mesh_checks.py) · [Numerical results](principal-mesh-checks.json)
