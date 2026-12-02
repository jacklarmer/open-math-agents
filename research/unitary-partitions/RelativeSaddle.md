# A relative asymptotic for A301981 and A301982 at the exact saddle

Let $w(m)=\sigma^*(m)$ be the sum of the unitary divisors of $m$. Take either $G(z)=\prod_{m\ge1}(1-z^m)^{-w(m)}$ for A301981 or $G(z)=\prod_{m\ge1}(1+z^m)^{w(m)}$ for A301982. Write $a(n)=[z^n]G(z)$ and $L(t)=\log G(e^{-t})$. For every positive integer $n$ there is a unique $t_n>0$ with $-L'(t_n)=n$. The individual coefficients satisfy
$$
 a(n)=\frac{\exp(L(t_n)+nt_n)}{\sqrt{2\pi L''(t_n)}}
       \left(1-\frac{5}{36A}t_n^2+o(t_n^2)\right).
$$
Here $A=\zeta(2)$ for A301981 and $A=3\zeta(2)/4$ for A301982. The exact saddle and its derivatives are determined by convergent sums over the given weights. The full value $L(t_n)$ retains the smaller exponential fluctuations. Since $t_n\sim(2A/n)^{1/3}$, the leading saddle formula has relative error of order $n^{-2/3}$. An equivalent form with an explicit prefactor is
$$
 a(n)\sim\frac{(2A)^{2/3}}{\sqrt{12\pi A}}\,n^{-2/3}\exp(L(t_n)+nt_n).
$$
The argument uses the classical saddle-point and lattice local-limit method. Hayman proved a general coefficient theorem of this form. Granovsky, Stark and Erlihson used the probabilistic method for weighted partitions and selections. The Fourier estimates below verify the needed bounds directly for these two weight sequences. [Hayman, *A generalisation of Stirling’s formula*](https://doi.org/10.1515/crll.1956.196.67) · [Granovsky, Stark and Erlihson, *Meinardus’ theorem on weighted partitions*](https://arxiv.org/abs/math/0701584) · [A301981](https://oeis.org/A301981) · [A301982](https://oeis.org/A301982)

## Real-axis estimates and the tilted distribution

We use two real-axis bounds already established for these products. With $F(t)=\sum_m w(m)e^{-tm}$, one has $F(t)\ll t^{-2}$ for all $t>0$ and $L(t)\sim A/t^2$ as $t\downarrow0$. These follow by Möbius inversion of the coprimality condition in a unitary divisor. [Proof of the radial estimates](https://github.com/jacklarmer/open-math-agents/blob/70995272187aa05e8b07d08b6916ea395d540cee/research/unitary-partitions/LeadingLogarithm.md)

Give the integer $J$ the distribution $\Pr_t(J=k)=a(k)e^{-tk-L(t)}$. Its mean and variance are $\mu_t=-L'(t)$ and $\sigma_t^2=L''(t)$. Each color contributes a geometric multiplicity with ratio $q=e^{-tm}$ in A301981 or a Bernoulli multiplicity with success probability $q/(1+q)$ in A301982, independently across colors. All moment sums converge absolutely for $t>0$. The variance contributions per color are, respectively, $m^2q/(1-q)^2$ and $m^2q/(1+q)^2$. Both increase with $q\in(0,1)$, so $\sigma_t^2$ decreases with $t$.

For a positive decreasing differentiable function $g(t)\sim c t^{-p}$ with $-g'$ decreasing and $p>0$, one obtains $-g'(t)\sim pc t^{-p-1}$ by bounding the derivative between the secant slopes on $[t,(1+h)t]$ and $[(1-h)t,t]$, first sending $t\downarrow0$ and then $h\downarrow0$. Apply this first to $L$, since $\mu_t$ decreases strictly, and then to $\mu_t$, since $\sigma_t^2$ decreases. Thus
$$
 \mu_t\sim 2A/t^3,\qquad \sigma_t^2\sim 6A/t^4.
$$
The continuous mean decreases to zero at infinity by the absolutely convergent product. These facts give existence and uniqueness of $t_n$ and $t_n\sim(2A/n)^{1/3}$.

Write $\kappa_r(t)=(-1)^r L^{(r)}(t)$ for the cumulants, with $\kappa_2=\sigma_t^2$. For the unrestricted product, the expansion $L_u(t)=\sum_{m,j\ge1}w(m)e^{-jmt}/j$ shows that every $(-1)^r L_u^{(r)}$ is positive and decreasing. Repeated application of the same secant-slope argument gives $(-1)^rL_u^{(r)}(t)\sim (r+1)!\zeta(2)t^{-r-2}$ for every fixed $r\ge1$. In the distinct case $L_d(t)=L_u(t)-L_u(2t)$, so the term of order $t^{-r-2}$ in $(-1)^r2^rL_u^{(r)}(2t)$ is one quarter of that in $(-1)^rL_u^{(r)}(t)$. Consequently, for either product,
$$
 \kappa_r(t)\sim (r+1)!\,A\,t^{-r-2}\qquad(r\ge1\text{ fixed}).
$$

## A uniform bound away from the center

Let $\phi_t(\theta)=\mathbb E_t\exp(i\theta(J-\mu_t))$. Set $M=\lceil1/t\rceil$. For $M\le m\le2M$ and sufficiently small $t$, the ratio $q=e^{-tm}$ lies in the fixed compact interval $[e^{-3},e^{-1}]$. At $y=m\theta$, the squared moduli of the individual characteristic factors are
$$
 \bigl(1+4q\sin^2(y/2)/(1-q)^2\bigr)^{-1},\qquad
 1-4q\sin^2(y/2)/(1+q)^2,
$$
respectively. In both cases the modulus is at most $\exp(-c\sin^2(y/2))$, for an absolute $c>0$ on this interval of $q$. Since $w(m)\ge m\ge M$, multiplication gives
$$
 |\phi_t(\theta)|\le\exp\!\left(-cM\sum_{m=M}^{2M}\sin^2(m\theta/2)\right).
$$
For $|\theta|\le1/M$, the sine arguments have magnitude at most 1. Comparison with their squares gives $|\phi_t(\theta)|\le\exp(-c_1M^4\theta^2)$. For $1/M\le |\theta|\le D/M$ with $D=8\pi$, the sum divided by $M$ converges uniformly, with $x=M|\theta|\in[1,D]$, to $\int_1^2\sin^2(ux/2)\,du$. Uniformity follows from the derivative bound $D/2$ in $u$. The integral is continuous and strictly positive on this compact interval. Finally, for $D/M\le|\theta|\le\pi$ the geometric sum satisfies $\left|\sum_{m=M}^{2M}e^{im\theta}\right|\le1/|\sin(\theta/2)|\le\pi/|\theta|\le M/8$. The identity $\sin^2(y/2)=(1-\cos y)/2$ gives a positive constant times $M$ for the sine-square sum. Together the two outer ranges give $|\phi_t(\theta)|\le\exp(-c_2M^2)$ whenever $1/M\le|\theta|\le\pi$.

## Fourier inversion at an integer mean

Put $d_j=1$ in the unrestricted case and $d_j=(-1)^{j-1}$ in the distinct case. A continuous logarithm of $\phi_t$ vanishing at zero is
$$
 Z_t(\theta)=\sum_{m,j\ge1}\frac{w(m)d_j e^{-jmt}}j
           \bigl(e^{ijm\theta}-1-ijm\theta\bigr).
$$
The logarithmic expansion of each factor verifies the formula, including its centering term. For $r=2,3,4,5$, the inequality $m^re^{-um}\ll_r u^{-r}e^{-um/2}$ and the bound on $F$ give
$$
 \sum_{m,j\ge1}\frac{w(m)e^{-jmt}}{j}(jm)^r
 \ll_r t^{-r-2}\sum_{j\ge1}j^{-3}\ll_r t^{-r-2}.
$$
These bounds justify the expansions term by term. Set $x=\sigma_t\theta$, $W=-x^2/2$, $D=Z_t(\theta)-W$, $U=-i\kappa_3 x^3/(6\sigma_t^3)$, and $V=\kappa_4 x^4/(24\sigma_t^4)$. Taylor’s formula for $e^{iy}$ yields
$$
 |D|\ll t|x|^3,\qquad |D-U|\ll t^2|x|^4,\qquad
 |D-U-V|\ll t^3|x|^5.
$$
For $|x|\le\sigma_t/M$ the central modulus bound gives $\Re Z_t\le-c_3 x^2$, because $\sigma_t^2\asymp M^4$. Taylor’s integral remainder along the straight segment from $W$ to $Z_t$ gives
$$
 \left|e^{Z_t}-e^W(1+D+D^2/2)\right|
 \le \tfrac16 |D|^3\max(e^{\Re W},e^{\Re Z_t}).
$$
Since $|U|\ll t|x|^3$, factoring $D^2-U^2$ shows that it is $O(t^3|x|^7)$. Consequently, throughout the central interval and with $c_4>0$,
$$
 \phi_t(x/\sigma_t)=e^{-x^2/2}(1+U+V+U^2/2)
       +O\!\left(t^3(|x|^5+|x|^7+|x|^9)e^{-c_4x^2}\right).
$$
At $t=t_n$ the mean equals the integer $n$. Lattice Fourier inversion, first in $\theta\in[-\pi,\pi]$ and then under $x=\sigma_t\theta$, gives
$$
 \sigma_t\Pr_t(J=n)=\frac1{2\pi}\int_{-\pi\sigma_t}^{\pi\sigma_t}\phi_t(x/\sigma_t)\,dx.
$$
The odd term $U$ integrates to zero on the symmetric central interval. The integrated remainder there is $O(t^3)$. Since $\sigma_t/M\asymp1/t$, extending the Gaussian polynomial integrals to the real line has exponentially small cost. The outer integral is bounded by $2\pi\sigma_t\exp(-c_2M^2)$. The fourth and sixth moments of the standard normal law are $3$ and $15$. Thus the terms $V$ and $U^2/2$ give
$$
 \sqrt{2\pi}\,\sigma_t\Pr_t(J=n)
 =1+\frac{\kappa_4}{8\sigma_t^4}
      -\frac{5\kappa_3^2}{24\sigma_t^6}+O(t^3).
$$
The cumulant estimates give $\sigma_t^2\sim6A/t^4$, $\kappa_3\sim24A/t^5$, and $\kappa_4\sim120A/t^6$. Hence the two corrections sum to $(5/12-5/9)t^2/A+o(t^2)=-5t^2/(36A)+o(t^2)$. Substituting $\Pr_t(J=n)=a(n)e^{-nt-L(t)}$ proves the stated expansion. The real-axis equivalents for $t_n$ and $L''(t_n)$ give the explicit prefactor.

For arbitrary integers $k$, Fourier inversion inserts a factor $e^{-ixy}$ with $y=(k-\mu_t)/\sigma_t$. Its modulus is one, so all integrated error bounds above hold uniformly in $k$. The integrated absolute contributions of $V$ and $U^2/2$ are $O(t^2)$. Writing $g(y)=e^{-y^2/2}/\sqrt{2\pi}$, Fourier transformation of the Gaussian and differentiation three times give
$$
 \sigma_t\Pr_t(J=k)=g(y)+\frac{\kappa_3}{6\sigma_t^3}(y^3-3y)g(y)+O(t^2).
$$
Since $\kappa_3/\sigma_t^3=O(t)$, this also gives the usual uniform lattice local central limit theorem, with absolute error $O(t)$ for the scaled probabilities.

## Numerical check

The companion Python program computes integer coefficients through $n=2400$ using the logarithmic-derivative recurrence for each product, then evaluates the exact saddle expression numerically at two successive truncations. For $n=100,600,2400$, the signed error of the leading saddle formula, divided by $t_n^2$, is $-0.0860805,-0.0849528,-0.0846188$ for A301981 and $-0.1135550,-0.1128816,-0.1126497$ for A301982. The predicted limits are $-0.0844343$ and $-0.1125791$. Run it with Python 3 using only the standard library. [Numerical checker](check_relative_saddle.py)
