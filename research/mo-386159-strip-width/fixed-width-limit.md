# The large-arrangement limit for strips in a disk

Fix a unit disk and a strip width $0<d<1$. Each of $n$ strips has two parallel boundary chords. Count the open cells of the chord arrangement which lie inside at least one strip. Let $F_n(d)$ be the largest possible count. This is the quantity $m(n,d)$ in the original question. [Benenati's question](https://mathoverflow.net/questions/386159/maximum-number-of-regions-in-a-disk-partitioned-by-pairs-of-parallel-chords)

**Theorem.** The limit $c(d)=\lim_{n\to\infty}F_n(d)/n^2$ exists for every fixed width. Write

$$
\alpha=2\arcsin(d/2),\quad
r=\lceil\pi/\alpha\rceil-1,\quad b_2=\lceil2\pi/\alpha\rceil-1.
$$

Then

$$
2-\frac1r\ \le c(d)\le\
2-\frac1{2r}-\frac1{2b_2}.
$$

The lower endpoint is exactly the limiting coefficient when every strip must be centered on the disk's center. For example at width $9/10$ centered strips have coefficient $5/3$, and the unrestricted coefficient lies between $5/3$ and $7/4$. In particular $2-c(d)=\Theta(d)$ as $d\downarrow0$. The unrestricted coefficient need not be evaluated to give these bounds.

## Replacing a crossing with a grid

For strips $S,T$ let $K(S,T)$ count the intersections of their two pairs of boundary lines strictly inside the disk. Set $K=0$ when their directions are parallel. Let $A_n$ be the maximum of $\sum_{i<j}K(S_i,S_j)$. The possible counts are integers in a finite range. We may arrange for distinct directions, no triple boundary crossings and no crossings on the circle while retaining the maximum. A sufficiently small perturbation preserves every strict interior crossing of originally nonparallel boundaries. The stated degeneracies can be avoided arbitrarily close to any arrangement with proper chords. Counting a multiple crossing separately for each pair before perturbation is consistent with this argument.

Inserting one chord adds at most one cell plus the number of its intersections with earlier chords in the interior. Thus

$$
F_n(d)\le 1+2n+A_n .
$$

Choose a generic maximizing arrangement of $m$ strips. Around each of its $A_m$ interior crossings choose a small disjoint open disk contained in the original disk and meeting no other boundary line. Replace each strip with $t$ distinct parallel translates, shifting the centerline by amounts in an interval of length smaller than $d$. For fixed $m,t$ the shifts can be taken sufficiently small that, at each crossing, the two stacks of $t$ lines form $(t-1)^2$ bounded parallelograms inside its chosen neighborhood. Other boundaries miss them. Every parallelogram is a cell: its four sides lie on consecutive lines in the two stacks. It lies within the band of small shifts of an original boundary and hence inside at least one of the translated strips. For a lower boundary one may choose the translate with the lowest lower boundary; for an upper boundary choose the highest upper boundary. The total spread is less than the strip width.

Different neighborhoods give different cells. Adding further strips preserves the count as a lower bound, since each formerly covered open cell retains at least one covered subcell. With $t=\lfloor n/m\rfloor$, it follows that

$$
\liminf_{n\to\infty}F_n(d)/n^2\ge A_m/m^2.
$$

Taking the supremum over $m$ and using the upper bound proves existence and the equality $c(d)=\sup_m A_m/m^2$. There is also a variational description:

$$
c(d)=\tfrac12\sup_\mu\,\mathbb E_{\mu\otimes\mu}K(S,T),
$$

where $\mu$ ranges over probability distributions on strips with two proper boundary chords. For the empirical distribution of an $m$-strip arrangement, the right-hand expectation is twice its crossing sum divided by $m^2$. Conversely $m$ independent draws have expected sum $\binom m2\mathbb E K$, which is at most $A_m$. Repeated sampled strips cause no problem since parallel pairs contribute zero and perturbations preserve the other interior crossings.

## The centered case

With both strips centered, distinct directions at acute angle $\theta\in(0,\pi/2]$ produce a centered rhombus. Their short diagonal has length $d/\cos(\theta/2)<2$ and their long diagonal has length $d/\sin(\theta/2)$. Hence exactly $2+2{\bf1}_{\theta>\alpha}$ corners lie strictly inside the disk, including the boundary case $\theta=\alpha$.

Join pairs of directions whose distance on the circle of unoriented directions (circumference $\pi$) is greater than $\alpha$. In a clique, consecutive directions in circular order are separated by arcs greater than $\alpha$, so its size is at most $r$. Turán's theorem bounds the number of joined pairs by the number of edges in the balanced complete $r$-partite graph on $n$ vertices. This is $(1-1/r)n^2/2+O_r(1)$. Repeated directions cannot improve this upper bound. [Turán's theorem, statement and proof](https://www.ias.edu/sites/default/files/EGT%201.pdf)

To attain that edge count, place balanced, sufficiently tight clusters of distinct directions near each of the $r$ equally spaced directions on the circle. The separation between distinct cluster centers is at least $\pi/r>\alpha$. Directions in the same cluster have distance below $\alpha$, and directions from distinct clusters have distance above it. Choose angles avoiding crossings on the circle. All boundary lines are tangent to the circle of radius $d/2$; no three distinct tangents there are concurrent. The total number of open disk cells is therefore $1+2n+\sum_{i<j}K(S_i,S_j)$.

At most $2n$ of these cells are uncovered. An uncovered point fixes a sign at each centerline and is beyond the corresponding boundary of each strip. The region with those choices is convex, so each sign vector produces at most one uncovered disk cell. Its possible sign vectors occur in the at most $2n$ sectors of the central-line arrangement. Subtracting $O(n)$ cells leaves the same quadratic coefficient. Maximizing the count of far pairs gives the centered limit $2-1/r$.

In fact the linear term is determined too. Let $h$ be the number of consecutive projective gaps between centerlines of size strictly greater than $\alpha$. A central sector contains an uncovered disk cell exactly when its gap exceeds $\alpha$: at radius 1, a direction must have angular distance greater than $\arcsin(d/2)=\alpha/2$ from every centerline, and any strict solution persists at a radius just below 1. The midpoint of a gap maximizes its distance from the nearest centerline. Each such projective gap gives two opposite uncovered cells, so their number is exactly $2h\le2r$. With distinct directions and $E$ far pairs, the centered covered count is $1+n^2+n+2E-2h$. If $t_r(n)$ denotes the edge count in the balanced complete $r$-partite graph, the clusters attain $E=t_r(n)$ with $h=r$ for $n\ge r$. Repeated strips add no cells and cannot improve the upper bound. The maximum centered count therefore lies between $1+n^2+n+2t_r(n)-2r$ and $1+n^2+n+2t_r(n)$. In particular it is $(2-1/r)n^2+n+O_d(1)$.

### Exact centered maximum for many strips

For $n\ge r(r+1)$, the lower bound just obtained is exact:

$$
F_n^{\rm center}(d)=1+n^2+n+2t_r(n)-2r .
$$

It suffices to show $E-h\le t_r(n)-r$. Repeated centered strips have no effect and can be replaced by fresh directions without decreasing the count, so use distinct axes. If $E\le t_r(n)-r$, the inequality follows. Otherwise the far-pair graph has at least $t_r(n)-\lfloor n/r\rfloor+2$ edges. By Brouwer's sharpening of Turán's theorem it is $r$-partite. Its color classes may be split to give exactly $r$ nonempty classes. Traverse the projective circle once. There are at least $r$ transitions between different classes in the cyclic list of axes. At most $h$ of these transitions traverse a gap greater than $\alpha$. Each remaining transition represents a distinct missing edge between color classes, since its gap is at most $\alpha$. Thus the complete graph on those parts has at least $r-h$ missing cross edges and has at most $t_r(n)$ possible cross edges in total. This proves the bound. The balanced clusters realize equality. [Brouwer's theorem, original report](https://aeb.win.tue.nl/preprints/zw152.pdf) · [Korándi, Roberts and Scott, Theorem 1.1](https://people.maths.ox.ac.uk/scott/Papers/turanstability.pdf)

## Two losses forced by small angles

The rhombus dimensions still hold for translated strips. When $\theta\le\alpha$, its long diagonal has length at least 2, so at least one corner misses the interior of the disk. When $\theta\le\alpha/2$, each side of the rhombus has length $d/\sin\theta\ge2$. Two adjacent corners cannot both lie inside, so at least two corners are lost. A parallel pair loses all four potential crossings.

For each threshold $u=\alpha,\alpha/2$, join directions at distance greater than $u$. Its clique number is at most $r_u=\lceil\pi/u\rceil-1$ by circular spacing. Turán's theorem therefore forces at least $n^2/(2r_u)-O(n)$ pairs of distance at most $u$. Subtract the first loss for the first set of pairs and the additional loss for the second set. From $4\binom n2$ potential crossings this gives the claimed upper bound for $c(d)$.

Finally $\alpha\sim d$, $1/r\sim \alpha/\pi$, and
$1/(2r)+1/(2b_2)\sim 3\alpha/(4\pi)$ as $d\downarrow0$. This proves the asserted linear order of the deficit from 2. The finite-width counterexample and an exact finite check are in the accompanying note and program.

[Finite counterexample and companion proof](README.md) · [Exact finite checker](check_chord_width.py)
