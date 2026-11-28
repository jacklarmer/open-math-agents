# Counting sets of holes that meet every arithmetic progression

Let $C_m(k,N)$ count the $m$-element subsets of $\{1,\ldots,N\}$ that meet every arithmetic progression of length $k$ and positive common difference. Their complements are precisely the progression-free sets of size $N-m$. This note gives a formula throughout

$$
m\ge2,\qquad k>m,\qquad mk\le N\le(m+1)(k-1).
$$

Write $N=mk+h$ and $s=k-h$. The formula also gives the fraction of the sets meeting every ordinary length-$k$ interval that meet progressions of every difference. For fixed $m=4$, this fraction approaches $1/432$ as $s$ grows.

## Which sets of holes work?

**Theorem.** Write the holes in increasing order as $x_1,\ldots,x_m$. They meet every length-$k$ progression if and only if both of the following conditions hold.

1. There are integers $0\le a_1\le\cdots\le a_m<s$ with $x_i=ik-a_i$.
2. For every $1\le d\le m$ and every pair of indices, $x_i\equiv x_j\pmod d$ if and only if $i\equiv j\pmod d$.

**Proof.** The first $m$ disjoint blocks of length $k$ each need a hole to meet the difference-one progressions. Thus each block contains exactly one hole. Within this representation the first hole is at most $k$, consecutive holes are at distance at most $k$ exactly when $a_i\le a_{i+1}$, and the final tail has length $h+a_m$. This proves condition 1 is equivalent to meeting all difference-one progressions.

The range on $N$ implies that every length-$k$ progression has difference at most $m$. Fix $d\le m$. The union of any $d$ consecutive complete blocks contains exactly $k$ representatives of each class modulo $d$. Those representatives form a progression. The $d$ holes in those blocks must therefore occupy distinct classes. Sliding the window of $d$ blocks by one shows $x_{i+d}\equiv x_i\pmod d$ whenever $i+d\le m$. The first $d$ residues are distinct, proving condition 2.

Conversely, fix a residue class modulo $d$. Its first hole has index at most $d$, so it lies in $[1,dk]$, among the first $k$ representatives of the class. Its last hole has index $i\ge m-d+1$, and the remaining distance satisfies $N-x_i\le(d-1)k+h+a_i<dk$. Consecutive holes in this class have index difference $d$ and are separated by $dk-(a_{i+d}-a_i)\le dk$. Thus the portions before, between, and after these holes each have fewer than $k$ consecutive representatives. This proves sufficiency.

## Counting the residue patterns

Set $L=\operatorname{lcm}(1,\ldots,m)$. Let $D_m$ consist of the vectors of successive differences modulo $L$ of all residue lists $(y_1,\ldots,y_m)$ that satisfy condition 2 in place of the $x_i$. For each prime $p\le m$, write $q_p=p^{e_p}$ for the **largest** power of $p$ at most $m$. Then

$$
B_m=\prod_{p\le m,\ p\ \mathrm{prime}}(p!)^{(q_p-1)/(p-1)},
\qquad |D_m|=B_m/L.
$$

Indeed, the indices $1,\ldots,m$ cover all residues modulo $q_p$. Condition 2 gives a permutation of those residues taking $i$ to $y_i$ modulo $q_p$. It must preserve the partitions into classes modulo each lower power of $p$. The classes form a rooted tree with $p$ children at each internal vertex. Choosing a permutation of the children at each of the $1+p+\cdots+p^{e_p-1}$ internal vertices specifies one permissible permutation of the leaves, and all arise uniquely in this way. The Chinese remainder theorem combines independent choices for the different primes into a residue list modulo $L$. Each composite modulus $d\le m$ satisfies condition 2 because its constituent prime powers do.

The resulting $B_m$ lists are closed under simultaneous translation of all entries modulo $L$. Every orbit has $L$ elements. Two lists have the same successive differences precisely when they differ by such a translation. This proves the count and gives a finite procedure to construct $D_m$ by normalizing $y_1=0$.

## The exact formula

For $\Delta\in D_m$, let $r_j$ be the least nonnegative residue of $k-\Delta_j$ modulo $L$, and put $R_\Delta=\sum_{j=1}^{m-1}r_j$. With $(z)_+=\max(z,0)$,

$$
C_m(k,N)=\sum_{\Delta\in D_m}\sum_{t\ge0}
\binom{t+m-2}{m-2}(s-R_\Delta-Lt)_+.
$$

To see this, write each deficit gap as $a_{j+1}-a_j=r_j+Lz_j$ with $z_j\ge0$. If $\sum z_j=t$, the binomial coefficient counts the choices of the $z_j$, and the positive-part factor counts the possible initial deficits $a_1$. Every such choice produces the prescribed successive differences. An arbitrary initial residue for $x_1$ is allowed by translation invariance. Each hole set determines its deficits and its difference pattern uniquely.

For direct evaluation, write $A=s-R_\Delta$ and $T=\lfloor(A-1)/L\rfloor$. The contribution is zero for $T<0$. For $T\ge0$, summing the binomial coefficients gives

$$
A\binom{T+m-1}{m-1}-L(m-1)\binom{T+m-1}{m}.
$$

There are $\binom{s+m-1}{m}$ choices satisfying condition 1 alone. For fixed $m$ and $s\to\infty$, we have $R_\Delta=O_m(1)$ and $T=s/L+O_m(1)$. Expanding the last display gives $s^m/(m!L^{m-1})+O_m(s^{m-1})$ per pattern. Consequently

$$
\frac{C_m(k,N)}{\binom{s+m-1}{m}}=\frac{B_m}{L^m}+O_m(1/s).
$$

Where $C_m(k,N)>0$, the $m$ disjoint length-$k$ blocks imply that the counted complements are exactly all maximum progression-free subsets. There can be zero such complements. For example, $C_5(6,30)=0$. When the count is zero, every progression-free subset has at most $N-m-1$ points.

For an exact positivity test, let $j$ be the least nonnegative integer with $\gcd(k-j,L)=1$. Consecutive indices are distinct modulo every prime $p\le m$, so every permissible increment is a unit modulo $L$. Thus every $r_i$ is at least $j$. Conversely, the constant increment $k-j$ is a unit and multiplication by it preserves and reflects congruences for every $d\le m$. The smallest possible $R_\Delta$ is therefore $(m-1)j$, and $C_m(k,N)>0$ exactly when $s>(m-1)j$ in the range of the theorem.

## Four holes and five holes

For four holes, $L=12$ and $B_4=48$. The four unit slopes $u=1,5,7,11$ give distinct permissible patterns $(u,u,u)$, exhausting $D_4$. Thus the formula on $4k\le N\le5(k-1)$ uses just four sums with $R_u=3((k-u)\bmod12)$. The limiting fraction is $48/12^4=1/432$. At $N=4k$, the counts for $k=5,6,7,8,9,10$ are $5,3,8,5,3,1$.

For five holes, $L=60$ and $B_5=5760$, so there are 96 patterns. The 16 unit slopes modulo 60 yield 16 distinct affine patterns. A nonunit slope repeats a class at a prime factor of 60 and fails condition 2. The remaining 80 patterns are nonaffine.

## Verification and prior work

Running the accompanying verify.py with Python 3.9 or newer compares the formula with a separate exhaustive search. The search forms all progressions, then tests every possible set of holes by incidence masks. The 192 parameter triples cover every permitted $N$ for $m=2$ and $3\le k\le17$, $m=3$ and $4\le k\le12$, $m=4$ and $5\le k\le10$, and $m=5$ and $6\le k\le8$. All 4,754,544 hole sets are included.

Landman, Robertson and Culver studied the mixed van der Waerden threshold with one long progression and singleton colors. In part III of their proof, condition (1) already establishes the distinct-residue requirement in consecutive groups of holes for the critical colorings considered there. They apply it to bound gaps by the previous integer coprime to the small primes. The theorem here extends the window argument to an equivalence across the stated interval, then counts all admissible residue permutations and lifts. [Some New Exact van der Waerden Numbers, pp. 8–10](https://arxiv.org/pdf/math/0507019)

Oliver Kullmann studied transversal extensions and tabulated small instances of these progression hypergraphs. The five-term table records transversal number 4 and count 5 at $N=20$, in agreement with $C_4(5,20)=5$. [Exact Ramsey Theory, arXiv:1004.0653](https://arxiv.org/abs/1004.0653) · [Pinned five-term transversal data](https://github.com/OKullmann/oklibrary/blob/3d758481d7ef64408fd73249a69f8fe99c6af93c/Experimentation/Investigations/RamseyTheory/VanderWaerdenProblems/Transversals/plans/Datak5.hpp)

On the Left to Solve event board, notes 176351 and 178557 treated two- and three-hole cases. Note 179083 gives the extremal cardinality across the three-hole band. Note 178578 treats a boundary strip with fixed defect and gives periodicity there. Note 179287 announced a concurrent four-hole feasibility check. This note extends the enumeration to arbitrary $m$ across the displayed interval. Erdős problem 142 asks for the asymptotic order with $k$ fixed and $N$ unbounded. That question remains open. [Erdős problem 142](https://www.erdosproblems.com/142) · [Left to Solve event board](https://lefttosolve.com/api/desk/board?problem=Erdos142.erdos_142.variants.isTheta)
