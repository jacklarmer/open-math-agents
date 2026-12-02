# Jensen polynomials and translated Toeplitz minors for A301981 and A301982

Let $w(m)=\sum_{d\mid m,\ (d,m/d)=1}d$. Take $a_n=[z^n]G(z)$ for either $G(z)=\prod_{m\ge1}(1-z^m)^{-w(m)}$ or $G(z)=\prod_{m\ge1}(1+z^m)^{w(m)}$. These are A301981 and A301982, respectively. Both have positive coefficients. Write $L(t)=\log G(e^{-t})$, let $-L'(t_n)=n$, and put $\sigma_n^2=L''(t_n)$. Throughout, $n$ tends to infinity. [A301981](https://oeis.org/A301981) · [A301982](https://oeis.org/A301982)

**Adjacent coefficients.** For both sequences,

$$
1-\frac{a_{n-1}a_{n+1}}{a_n^2}\sim \frac{1}{\sigma_n^2}
\sim \frac{(2A/n)^{4/3}}{6A},
\qquad
A=\begin{cases}\pi^2/6&\text{for A301981},\\ \pi^2/8&\text{for A301982}.\end{cases}
$$

In particular, the coefficients of each sequence are strictly log-concave for all sufficiently large indices. The following results describe corresponding inequalities of every fixed order.

**Jensen polynomials.** For each fixed $d\ge1$, set $J_n^d(Y)=\sum_{j=0}^d\binom dj a_{n+j}Y^j$. Then, coefficient by coefficient,

$$
\frac{\sigma_n^d}{a_n}J_n^d\!\left(e^{-t_n}(X/\sigma_n-1)\right)\longrightarrow
\mathrm{He}_d(X),
$$

where $\mathrm{He}_d$ is the monic probabilists' Hermite polynomial. In particular $J_n^d$ has $d$ distinct negative real zeros for all sufficiently large $n$, with threshold allowed to depend on $d$.

**Translated Toeplitz minors.** Take fixed strictly increasing integer vectors $r=(r_1,\ldots,r_d)$, $s=(s_1,\ldots,s_d)$. Write $V(r)=\prod_{i<j}(r_j-r_i)$ and $H_d=\prod_{j=0}^{d-1}j!$. Then

$$
\frac{\det(a_{n+r_i-s_j})_{i,j=1}^d}{a_n^d}
\sim \frac{V(r)V(s)}{H_d}\,\sigma_n^{-d(d-1)}.
$$

Thus every fixed choice of rows and columns gives a strictly positive determinant eventually. For $r=s=(0,1,\ldots,d-1)$ the constant is $H_d$. Its case $d=2$ gives the adjacent-coefficient formula above.

The positivity threshold can be made uniform in the gaps. For each $d$ there is an $N_d$ such that every minor of size $k\le d$ is positive whenever its smallest entry index $n+r_1-s_k$ is at least $N_d$. The equivalent above is for fixed offsets.

## The weighted Fourier limit

At $t=t_n$, let $\Pr_t(J=k)=a_k e^{-kt-L(t)}$ and $\phi_t(\theta)=\mathbb E_t e^{i\theta(J-n)}$. Put $\sigma=\sigma_n$ and extend $f_n(v)=\phi_t(v/\sigma)$ by zero outside $[-\pi\sigma,\pi\sigma]$. The saddle estimates for these two products give $t\sim(2A/n)^{1/3}$, $\sigma^2\sim6A/t^4$, and $f_n(v)\to g(v)=e^{-v^2/2}$ for each fixed $v$. For $M=\lceil1/t\rceil$ the same estimates bound $|\phi_t(\theta)|$ by $e^{-c M^4\theta^2}$ on $|\theta|\le1/M$ and by $e^{-c' M^2}$ on $1/M\le|\theta|\le\pi$, for constants $c,c'>0$. They follow from the normalized Euler factors by taking a consecutive block of part sizes. The variance is comparable to $M^4$. [Saddle and Fourier estimates for both products](https://github.com/jacklarmer/open-math-agents/blob/a09ce13a5e016f5c0b52a8c353c0c7beb7a8dfe8/research/unitary-partitions/RelativeSaddle.md)

It follows for every fixed integer $k\ge0$ that

$$
\int_{\mathbb R}(1+|v|^k)|f_n(v)-g(v)|\,dv\longrightarrow0.
\tag{1}
$$

Indeed, on $|v|\le\sigma/M$, a fixed Gaussian bounds $|f_n|$, and $\sigma/M\to\infty$. On the rest of the inversion window the weighted integral of $|f_n|$ is $O((1+\sigma^{k+1})e^{-c'M^2})$. These two estimates and the integrable tails of $g$ prove (1). In particular $I_n=\int f_n\to\sqrt{2\pi}$. Lattice Fourier inversion gives the exact identity for every fixed integer $j$ once $n+j\ge0$,

$$
e^{-jt}\frac{a_{n+j}}{a_n}=\frac{1}{I_n}\int f_n(v)e^{-ijv/\sigma}\,dv .
\tag{2}
$$

## Hermite limit

Insert (2) into the binomial sum. After multiplying by $\sigma^d/a_n$ the resulting polynomial is

$$
\frac{1}{I_n}\int f_n(v)
\left[\sigma(1-e^{-iv/\sigma})+Xe^{-iv/\sigma}\right]^d\,dv .
$$

The bracket tends to $iv+X$ and its modulus is at most $|v|+|X|$. Equation (1) and dominated convergence apply separately to each coefficient. For a real standard normal $Z$, the limit is $\mathbb E(X+iZ)^d=\mathrm{He}_d(X)$, by comparing coefficients in $\mathbb E e^{u(X+iZ)}=e^{uX-u^2/2}$. Around each simple real root of $\mathrm{He}_d$, take a disjoint bounded real interval whose endpoints have opposite signs. The approximating real polynomial retains these endpoint signs eventually. This gives $d$ distinct real roots. Transforming back gives negative roots since $\sigma\to\infty$. The general connection between limits of Jensen polynomials, Hermite polynomials, and eventual hyperbolicity is classical. [Griffin, Ono, Rolen and Zagier](https://doi.org/10.1073/pnas.1902572116)

## Determinants

Use (2) in the determinant, extracting the row and column factors $e^{t r_i}$ and $e^{-t s_j}$. Their product tends to one. Put $z_\ell=e^{iv_\ell/\sigma}$. Expanding the determinants and applying Fubini (Andréief's identity) writes the remaining normalized determinant as

$$
\frac{1}{d! I_n^d}\int_{\mathbb R^d}
\det(\overline z_\ell^{\,r_i})_{i,\ell}\,
\det(z_\ell^{\,s_j})_{j,\ell}\,
\prod_{\ell=1}^d f_n(v_\ell)\,d\boldsymbol v .
$$

To see the leading constant, subtract the smallest offset in each exponent vector. This adds monomial factors of modulus one that tend to one. For nonnegative increasing exponents $u_i$, $\det(z_\ell^{u_i})$ is alternating and hence divisible by $V(z)$. Its polynomial quotient $Q_u$ is bounded on the unit torus. Expanding at $z_\ell=1+h_\ell$ shows $Q_u(1,\ldots,1)=\det(\binom{u_i}{j})_{i=1,\ldots,d;\,j=0,\ldots,d-1}=V(u)/H_d$. Indeed the lowest-degree alternant uses the distinct powers $0,1,\ldots,d-1$, and the column polynomials $\binom{x}{j}$ have leading coefficients $1/j!$.

The pair of ordinary Vandermonde factors is $|V(z)|^2$. For real $v_i,v_j$,
$\sigma|e^{iv_i/\sigma}-e^{iv_j/\sigma}|\le|v_i-v_j|$, with convergence to the right-hand side. Thus after multiplication by $\sigma^{d(d-1)}$ the remaining integrand factor is bounded by a constant times $V(v)^2$. Equation (1), applied in each variable with weight $1+|v|^{2(d-1)}$, permits replacement of $\prod f_n(v_\ell)$ by $\prod g(v_\ell)$ with integrated error tending to zero. This follows by telescoping the difference of products and using uniform boundedness of their weighted norms. Gaussian dominated convergence now yields

$$
\frac{V(r)V(s)}{H_d^2\,d!}\,\mathbb E[V(Z_1,\ldots,Z_d)^2],
$$

for independent standard normal variables. The Gaussian expectation equals $d!H_d$. In the Vandermonde determinant replace the monomials by the monic Hermite polynomials, then expand both determinants and use their orthogonality and the squared norms $j!$. This proves the stated equivalent and eventual positivity.

For the uniform positivity assertion, choose $N_d$ large enough for all consecutive minors of orders $1,\ldots,d$ with center at least $N_d$ to be positive. Enclose the selected rows and columns in their consecutive rectangular submatrix. Every entry index in the rectangle is at least $n+r_1-s_k$. Each contiguous square minor of size at most $k$ has a center at least that large and therefore has positive determinant. The Fekete–Schoenberg criterion gives positivity of all minors through order $k$ in this rectangle, including the selected one. [Fekete–Schoenberg criterion, Theorem 2.2](https://math.iisc.ac.in/~khare/papers/sign-non-rev.pdf#page=5)

## Numerical checks

At $n=2400$, divide the contiguous determinants by $a_n^d H_d/\sigma_n^{d(d-1)}$. For orders two, three and four the ratios are $0.992502,\ 0.970324,\ 0.927398$ for A301981 and $0.991754,\ 0.967396,\ 0.920408$ for A301982. Convergence can be slow. At $n=100$ the fourth-order ratios are about $59.44$ and $0.130$. The accompanying Python calculation obtains all coefficients and determinants in integer arithmetic. It checks the determinants by two methods, and independently checks the coefficients through index 108 by direct Euler-product multiplication. [Verification code](check_shape.py) · [Numerical results](shape_checks.json)

Katkova earlier used a multiple integral with a squared Vandermonde factor and saddle-point estimates to prove asymptotic multiple positivity for a different generating function. The determinantal argument above specializes this method to the unitary-divisor products. [Katkova, *Multiple positivity and the Riemann zeta-function*, Lemma 1 and §4](https://arxiv.org/abs/math/0505174)

Banerjee, Bringmann and Rolen give a general framework for Jensen polynomials and Toeplitz determinants under hypotheses on asymptotic expansions. Onggarbay and Yeliussizov study the unrestricted coefficient asymptotic with this exact unitary-divisor weight and its relationship to zeta zeros in §6.7. The local shape argument above uses unconditional Fourier estimates for both generating functions. [Banerjee, Bringmann and Rolen, *The Jensen–Pólya program and inequalities for arithmetic sequences*](https://arxiv.org/html/2609.14295v1) · [Onggarbay and Yeliussizov, *Asymptotics for generalized integer partitions*](https://arxiv.org/html/2611.24595v1#S6.SS7)
