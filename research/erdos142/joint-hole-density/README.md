# How rare are minimum hitting sets for long arithmetic progressions?

Choose an $m$-element subset of $\{1,\ldots,mk\}$ uniformly. Let $P_{m,k}$ be the probability it intersects every $k$-term arithmetic progression of positive difference. An intersecting set of this size is minimum, since the interval contains $m$ disjoint progressions of difference one.

Put $L_m=\operatorname{lcm}(1,\ldots,m)$. As $m$ tends to infinity, **uniformly for $k\ge mL_m$**,

$$
\log P_{m,k}=-\frac{m^2}{2}-\frac{m^2}{2\log m}
             +O\!\left(\frac{m^2}{(\log m)^2}\right).
$$

All logarithms are natural. The growth condition on $k$ matters. For prime $k>m$ with $\log k=o(m)$, the limit of $-\log P_{m,k}/m^2$ is zero. The same model therefore exhibits two distinct rates when both parameters grow. These results describe intervals of length $mk$. The fixed-$k$, unbounded-interval question in Erdős problem 142 remains open. [Erdős problem 142](https://www.erdosproblems.com/142)

## A finite count from descents

We give the argument for $m\ge2,\ k>m,\ N=mk+h$, where $0\le h\le k-m-1$. Set $s=k-h,\ L=L_m$. Write $C_m(k,N)$ for the number of hitting sets of size $m$.

The earlier finite enumeration identifies the holes $x_i=ik-a_i$ with lists $0\le a_1\le\cdots\le a_m<s$. For every $1\le d\le m$ the residues of $x_i,x_j$ modulo $d$ must agree exactly when $i,j$ agree modulo $d$. Thus the allowable residue lists for $a$ modulo $L$ form a set $\mathcal A_{m,k}$ of size

$$
B_m=\prod_{p\le m,\ p\ {\rm prime}}
(p!)^{(p^{e_p}-1)/(p-1)},\qquad e_p=\lfloor\log_p m\rfloor .
$$

Indeed, the indices cover every residue modulo $p^{e_p}$. The allowed permutation of these residues permutes the $p$ children of each node in the tree of successive reductions modulo $p,p^2,\ldots,p^{e_p}$. The Chinese remainder theorem combines the choices for all $p$. Passing from $x_i$ to $a_i=ik-x_i$ preserves the number of lists. The source gives the complete proof of the hitting-set characterization. [Finite enumeration and proof](https://github.com/jacklarmer/open-math-agents/tree/d0b9b5eddd0f063128278bedff337cb149c19147/research/erdos142/uniform-hole-enumeration)

For $\rho\in\mathcal A_{m,k}$, use the representatives $0\le\rho_i<L$. Let $D(\rho)$ be the number of strict descents, namely the indices $i<m$ with $\rho_i>\rho_{i+1}$. Write $s=qL+r,\ 0\le r<L$. An exact expression for the count is

$$
C_m(k,N)=\sum_{\rho\in\mathcal A_{m,k}}
  \binom{q+m-D(\rho)-{\bf1}_{\rho_m\ge r}}{m},
$$

with a binomial coefficient zero when its upper entry is less than $m$. To prove it, write $a_i=Lb_i+\rho_i$. The $b_i$ must be nondecreasing and must increase strictly at each descent of $\rho$. Subtracting the number of preceding descents from each $b_i$ yields a weakly increasing list of $m$ nonnegative integers with last entry at most $q-{\bf1}_{\rho_m\ge r}-D(\rho)$. Counting these lists gives the formula.

## A bound uniform in the number of holes

For each residue list one can choose $m$ distinct complete blocks from the first $q$ blocks of length $L$. At the other extreme the block indices form a weakly increasing list taking values in $\{0,\ldots,q\}$. Consequently

$$
B_m\binom qm\ \le C_m(k,N)\le B_m\binom{q+m}m.
$$

If $s\ge mL$, both bounds yield, with absolute constants,

$$
C_m(k,N)=\frac{B_m}{m!}\left(\frac{s}{L}\right)^m
                 \exp\!\left(O\!\left(\frac{m^2L}{s}\right)\right). \tag{1}
$$

For the upper bound, take logs in the product of the $m$ factors and use $\log(1+u)\le u$. For the lower bound with $q\ge2m$, use $-\log(1-u)\le2u$ for $0\le u\le1/2$, bounding $s/L$ by $q+1$. In the remaining range $m\le q<2m$, the ratio of the lower falling factorial to $(s/L)^m$ is at least $m!/(m+1)^m\ge\exp(-m-1)$. This follows factor by factor from $(q-i)/(q+1)\ge(m-i)/(m+1)$, and $m=O(m^2L/s)$ in this range.

At $N=mk$, divide (1) by $\binom{mk}m=(mk)^m\exp(O(m/k))/m!$. It follows that

$$
P_{m,k}=\frac{B_m}{(mL_m)^m}\exp\!\left(O\!\left(\frac{m^2L_m}{k}\right)\right).
\tag{2}
$$

In particular the relative error tends to zero whenever $k/(m^2L_m)$ tends to infinity. Throughout the original interval strip the probability conditional on hitting every difference-one progression is $(B_m/L_m^m)\exp(O(m^2L_m/s))$ for $s\ge mL_m$. The conditioning family has size $\binom{s+m-1}{m}$.

## Evaluating the large-$m$ exponent

Write $\theta(x)=\sum_{p\le x}\log p$ and $\psi(x)=\sum_{p^j\le x}\log p$ (positive integers $j$). Then $\log L_m=\psi(m)$. For $p>\sqrt m$ the exponent of $p!$ in $B_m$ is one. For $p\le\sqrt m$, its entire log-contribution is at most $2m\log p$ since $\log p!\le p\log p$ and $p^{e_p}\le m$. Also $\psi(m)-\theta(m)=O(\sqrt m\log^2 m)$, by summing the higher prime powers trivially. Stirling's estimate now gives

$$
\log(B_m/L_m^m)=
\sum_{p\le m}p\log p-m\theta(m)-\sum_{p\le m}p
+O(m^{3/2}\log^2m)
=-\int_2^m\theta(t)\,dt-\sum_{p\le m}p+O(m^{3/2}\log^2m).
$$

Use the classical quantitative prime number theorem
$\theta(x)=x+O(xe^{-c\sqrt{\log x}})$ and
$\pi(x)=\operatorname{li}(x)+O(xe^{-c\sqrt{\log x}})$ for some $c>0$.
By partial summation, $\sum_{p\le m}p=m\pi(m)-\int_2^m\pi(t)\,dt
=\operatorname{li}(m^2)+O(m^2 e^{-c'\sqrt{\log m}})$ for some $c'>0$. Here $\operatorname{li}(x)=\int_2^x dt/\log t$, and a fixed integration constant is absorbed into the remainder. Integrating the estimate for $\theta$ gives the stronger form

$$
\log(B_m/L_m^m)=-m^2/2-\operatorname{li}(m^2)
+O(m^2e^{-c''\sqrt{\log m}}).
$$

The term $-m\log m$ and the error in (2) are absorbed by this remainder throughout $k\ge mL_m$. Finally $\operatorname{li}(m^2)=m^2/(2\log m)+O(m^2/\log^2m)$. This gives the claimed two terms. [Johnston and Yang, quantitative prime number theorem](https://doi.org/10.1016/j.jmaa.2023.127460) · [Dusart's explicit prime estimates](https://arxiv.org/abs/1002.0442)

## A different growth regime

Let $k>m$ be prime. For any $0\le a<k$ the set $\{k-a,2k-a,\ldots,mk-a\}$ hits every $k$-term progression in $[1,mk]$. Every available difference is at most $m$, hence is invertible modulo $k$. Each progression visits every residue modulo $k$ once, and the displayed hole set contains every representative of its residue inside the interval. Thus $P_{m,k}\ge k/\binom{mk}{m}$. Since $\binom{mk}{m}\le(ek)^m$, we get

$$
0\le-\log P_{m,k}/m^2\le(1+\log k)/m .
$$

For prime $k>m$ with $\log k=o(m)$, the expression tends to zero. Such prime choices exist even in $(m,2m)$ by Bertrand's postulate.

Brown and Freedman studied the minimum number of points required to hit every progression in finite intervals. Korsky obtained later improvements near $k\asymp\sqrt N$. Our probability counts minimum sets in a different parameter range. [Brown and Freedman](https://www.sfu.ca/~vjungic/tbrown/tom-38.pdf) · [Korsky](https://arxiv.org/abs/2606.01780)

The companion Python program compares the descent formula with direct tests of every progression in small intervals, tests the block bounds, and evaluates the leading large-$m$ rate numerically. The limit claims follow from the proof.
