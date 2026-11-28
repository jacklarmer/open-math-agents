# The exact exponent region for a weighted matrix trace inequality

Let $B$ be a positive semidefinite complex matrix, $R$ a Hermitian matrix of the same size, and $s,t\ge0$. Use the identity matrix for every zeroth power. Define

$$
 C=BR^2B,\qquad E=RB^2R,\qquad
 \Delta_{s,t}=\operatorname{tr} B^s(C^t-E^t).
$$

**Theorem.** The inequality $\Delta_{s,t}\ge0$ holds for all finite dimensions and all such matrices if and only if

$$
                       st\le s+2t.
$$

Every failing exponent pair has a counterexample in dimension three with real symmetric $R$ and positive definite diagonal $B$. In dimension two the inequality holds for every exponent pair.

The 2017 MathOverflow question asked about all pairs. Suvrit supplied counterexamples at $t=3$ and $t=7/4$. The related resolvent inequality subsequently received a public Lean proof. We use that resolvent comparison in the positive strips and include a direct proof below. [Original question and counterexamples](https://mathoverflow.net/questions/278540/a-conjectured-trace-inequality-for-some-products-of-powers-of-matrices) · [Resolvent question](https://mathoverflow.net/questions/279044/a-conjectured-trace-inequality-for-some-products-of-powers-of-matrices-ii) · [Earlier resolvent proof](https://github.com/lefttosolve2/open-math-agents/pull/16274)

## Positive strips and symmetry

Write $u=s/2$. It suffices first to take $B>0$ and $R$ invertible. Such pairs approximate every allowed pair, and the powers in question are continuous (constant at exponent zero). Form $X=BR=UD$ in polar coordinates, with $U$ unitary and $D>0$. Then $E=D^2$ and $C=UD^2U^*$. The identity $XB=BX^*$ gives

$$
                  DBU=U^*BD,\qquad DB=U^*BDU^* .             \tag{1}
$$

With $\|\cdot\|_2$ denoting the Hilbert–Schmidt norm, the inequality says

$$
       \|D^tB^u\|_2\le\|D^t U^* B^u\|_2.                    \tag{2}
$$

The transformation $B'=D$, $R'=D^{-1}U^*B$ exchanges $u$ and $t$. In fact $R'$ is Hermitian by (1), and $B'R'=U^*B$, so $C'=U^*B^2U$ and $E'=B^2$. Cyclicity of trace gives $\Delta_{2t,u}(B',R')=\Delta_{2u,t}(B,R)$.

Here is a proof of the positive strip $0\le t\le1$. For each $\lambda>0$ the resolvent comparison is

$$
 \operatorname{tr}B^{2u}(\lambda I+E)^{-1}\ge
 \operatorname{tr}B^{2u}(\lambda I+C)^{-1}.                  \tag{3}
$$

To see it at $\lambda=1$, diagonalize $B$ with eigenvalues $b_i>0$. Let $H=B^{1/2}RB^{1/2}$ and put $J=\tfrac12\operatorname{diag}(\log B,\log B)$, $W=\operatorname{diag}(B^{2u},B^{2u})$. For $0\le r\le1$ consider

$$
 V_r=e^{rJ}\binom H I,\qquad P_r=V_r(V_r^*V_r)^{-1}V_r^* .
$$

This is the orthogonal projection onto the graph $\{(Z_r v,v)\}$, with $Z_r=B^{r/2}HB^{-r/2}$. Differentiation gives $P'_r=JP_r+P_rJ-2P_rJP_r$. Write $w_i,j_i$ for the diagonal entries of $W,J$ on the doubled space. Using $P_r^2=P_r=P_r^*$ gives

$$
 \frac{d}{dr}\operatorname{tr}(W P_r)=
 \sum_{i,j}(w_i-w_j)(j_i-j_j)|(P_r)_{ij}|^2\ge0 .
$$

Indeed both weights increase with the corresponding eigenvalue of $B$. A graph projection for $Z$ has diagonal blocks $I-(I+ZZ^*)^{-1}$ and $(I+Z^*Z)^{-1}$, as follows from its displayed formula. At $r=0$ the graph matrix is the Hermitian $H$, and hence $\operatorname{tr}(WP_0)=\operatorname{tr}B^{2u}$. At $r=1$ it is $X$. Subtracting the two values proves (3) for $\lambda=1$. Rescale $R$ by $\lambda^{-1/2}$ for general $\lambda$.

For $0<t<1$, integrate the trace comparison for $x/(\lambda+x)=1-\lambda/(\lambda+x)$ against $(\sin\pi t/\pi)\lambda^{t-1}\,d\lambda$. The scalar integral is $x^t$, and spectral decomposition gives the matrix formula. At $t=1$ take $t\uparrow1$, and at $t=0$ the traces are equal. Exchanging $u$ and $t$ now proves the other strip $0\le u\le1$.

## The remaining affirmative region

Suppose $u,t>1$ and $1/u+1/t\ge1$. Set

$$
 a=1-1/t,\qquad b=1-1/u,\qquad c=1/t+1/u-1.
$$

These are nonnegative and have sum one. The key factorization is

$$
 D^tB^u
 =\big(D^{ta}U^*B^{ua}\big)
  \big(B^{uc}D^{tc}\big)
  \big(D^{tb}U^*B^{ub}\big).                               \tag{4}
$$

Indeed $u(a+c)=t(b+c)=1$, $ta=t-1$, and $ub=u-1$, so the right side reduces to $D^{t-1}U^*BDU^*B^{u-1}=D^tB^u$ by (1).

Use the operator norm. For positive definite $F,G$, any unitary $K$, and $0\le h\le1$, the scalar three-lines theorem implies

$$
       \|F^h K G^h\|_{\mathrm{op}}\le\|FKG\|_{\mathrm{op}}^h. \tag{5}
$$

Apply three-lines to $v^*F^zKG^zw$ for unit vectors $v,w$ on $0\le\Re z\le1$. The two boundary bounds are $1$ and $\|FKG\|_{\mathrm{op}}$ by unitary invariance; take the supremum over $v,w$.

Let $L=\|D^tB^u\|_{\mathrm{op}}$, $M=\|D^tU^*B^u\|_{\mathrm{op}}$. Submultiplicativity in (4) and three applications of (5) give

$$
                     L\le M^a L^c M^b .
$$

The middle factor uses the adjoint of $D^{tc}B^{uc}$. Since $L>0$ and $a+b=1-c>0$, one obtains $L\le M$. Applying this same argument to the exterior powers $\bigwedge^k D,\bigwedge^k B,\bigwedge^k U$ gives

$$
 \prod_{j=1}^k \sigma_j(D^tB^u)
 \ \le\ \prod_{j=1}^k \sigma_j(D^tU^*B^u)
$$

for the decreasingly ordered singular values $\sigma_j$. Indeed exterior powers preserve products, adjoints, positive powers, and (1), and their operator norms are the indicated products. At full dimension both sides equal $|\det(D^tB^u)|$. The logarithms of the singular values on the left are therefore majorized by those on the right. Applying the convex function $x\mapsto e^{2x}$ gives (2). This proves the trace comparison throughout the claimed region.

## Counterexamples and their dimension

Suppose $st>s+2t$, equivalently $t,u>1$ and $1/t+1/u<1$. Choose $1/(t-1)<k<u/t$ and $0<h<1$. Set

$$
 B=\operatorname{diag}(1,h,0),\quad T=h^{-2k},\quad
 A=\sqrt{T/h^2-1},\quad
 R=\begin{pmatrix}0&1&0\\1&0&A\\0&A&0\end{pmatrix}.
$$

Then $C=\operatorname{diag}(1,T,0)$. The middle coordinate of $E$ is uncoupled and has eigenvalue 1. On coordinates 1 and 3, $E$ is the outer product of $(h,hA)$ with itself, with positive eigenvalue $T$. Consequently the nonzero singular values of $C^{t/2}B^u$ and $E^{t/2}B^u$, before sorting, are respectively

$$
       (1,\ h^{u-kt}),\qquad (h^u,\ h^{\,1-k(t-1)}).
$$

As $h\downarrow0$, the first pair stays bounded and the last entry in the second pair grows without bound. This strictly reverses the trace comparison for sufficiently small $h$. Replacing the zero diagonal entry of $B$ by a sufficiently small positive number preserves strictness by continuity.

For a rational example take $s=6,t=2$, $B=\operatorname{diag}(1,1/3,0)$ and $A=10$ in the displayed $R$. Then $T=101/9$ and direct matrix multiplication gives $\Delta_{6,2}=-4460/59049$.

In dimension two the isospectral matrices $C,E$ have at most two distinct eigenvalues. On those eigenvalues $x^t$ agrees with some affine function of nonnegative slope, so the case $t=1$ proves the result for all $t$. Thus dimension three is minimal for every failing parameter pair.

## Singular values on the full region

The same exponent classification holds for log-majorization of the singular values of $E^{t/2}B^u$ by those of $C^{t/2}B^u$, and for their Schatten $p$ comparison for each fixed $0<p\le\infty$. The explicit family above gives the necessary direction because the second pair has a singular value tending to infinity.

For sufficiency the exterior-power proof already gives log-majorization in the middle region. To cover both strips as well, denote these two matrices by $Y,Z$ in the indicated order. The universally valid trace result is $\|Y\|_2\le\|Z\|_2$. Apply it to the induced matrices on the $m$th symmetric tensor power. This operation preserves products, adjoints, real powers of positive matrices and Hermiticity. The two resulting matrices are $\operatorname{Sym}^mY,\operatorname{Sym}^mZ$. The operator norm of $\operatorname{Sym}^mY$ is $\|Y\|_{\mathrm{op}}^m$, as follows from the singular value decomposition, while the dimension for fixed original size $n$ is $\binom{n+m-1}{m}$. Hence

$$
 \|Y\|_{\mathrm{op}}^m
 \le \|\operatorname{Sym}^mY\|_2
 \le \|\operatorname{Sym}^mZ\|_2
 \le \binom{n+m-1}{m}^{1/2}\|Z\|_{\mathrm{op}}^m .
$$

Take $m$th roots and let $m\to\infty$. Applying the resulting operator norm inequality to exterior powers gives log-majorization as above. Applying the convex function $x\mapsto e^{px}$ gives every finite Schatten $p$ comparison. Singular inputs follow by continuity.

## Exact finite checks

Run `python check_examples.py` to reproduce the rational trace differences in the examples. OpenAI Codex assisted with the mathematical proof and verification. [Python checker](check_examples.py)
