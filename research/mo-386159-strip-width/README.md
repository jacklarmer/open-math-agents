# The width matters in a disk cut by pairs of parallel chords

For the unit disk, let $m(n,d)$ denote the maximum number of cells contained in at least one of $n$ strips of common width $0<d<1$. The boundary lines of each strip support its paired chords. Penelope Benenati conjectured that $m$ depends only on $n$. In the comments, Joseph O'Rourke observed the quadratic upper bound from a line arrangement, and MattF (user44143) proposed the formula $1+2n(n-1)$. [Original question and comments](https://mathoverflow.net/questions/386159/maximum-number-of-regions-in-a-disk-partitioned-by-pairs-of-parallel-chords)

We prove
$$
m(13,1/13)=313,\qquad m(13,9/10)\le309.
$$
More generally, $m(n,1/n)=1+2n(n-1)$ for $n\ge2$, whereas for every fixed $d>0$ the upper limit of $m(n,d)/n^2$ is strictly below $2$.

**A universal upper bound.** Suppose $s$ distinct unoriented directions occur, with multiplicities $n_1,\ldots,n_s$. Put $P=\sum_j\binom{n_j}{2}$. There are at most $2n$ distinct boundary lines. Each newly inserted line adds at most one plus its number of intersections with earlier nonparallel lines. Two strips of different directions contribute at most four such intersections. Consequently the plane has at most $1+2n+4(\binom n2-P)$ cells in total. At least $2s$ plane cells are uncovered. The lines through the origin parallel to the $s$ directions cut the circle of directions into $2s$ arcs with different sign vectors relative to the normals. A sufficiently distant point along a ray in each arc is beyond all strips and its sign vector distinguishes its cell. Each plane cell intersects the disk in a convex set, so clipping to the disk can only decrease the covered count. Since $P\ge n-s$, this gives
$$
m(n,d)\le1+2n+4\binom n2-4P-2s\le1+2n(n-1).
$$

**Attainment for small widths.** For $n\ge2$, take centered strips with equally spaced normal directions $j\pi/n$ for $0\le j<n$. All supporting lines are tangent to the circle of radius $d/2$, so no three are concurrent. If two normal directions subtend an acute or right angle $\theta$, their farthest pair of boundary-line crossings is at distance $d/(2\sin(\theta/2))$ from the origin, by the right triangle between the center, a tangency point and that crossing. As $\theta\ge\pi/n$, every crossing lies in the disk interior whenever $d<2\sin(\pi/(2n))$. Inserting the chords then gives exactly $1+2n+4\binom n2$ cells.

An uncovered point determines a sign at each strip and so belongs to one of the $2n$ angular chambers cut out by the central lines. Within each chamber the uncovered part is convex, being an intersection of chosen halfplanes and the disk. The unit vector on the chamber bisector has absolute projection at least $\sin(\pi/(2n))>d/2$ on every strip normal. Scaling it slightly inward gives an uncovered interior point. Hence exactly $2n$ cells are uncovered, yielding $m(n,d)=1+2n(n-1)$ throughout this small-width range. In particular $d=1/n$ is in range, since $\sin x\ge2x/\pi$ on $[0,\pi/2]$.

**Crossings lost at fixed width.** Regard unoriented directions as points on a circle of circumference $\pi$, with angular distance $\theta\in[0,\pi/2]$. Set $\beta=\arcsin(d/2)$ and $\alpha=2\beta$. For two nonparallel strips of identical width, the four boundary-line intersections are the vertices of a rhombus with side $d/\sin\theta$ and long diagonal $d/\sin(\theta/2)$. The side formula follows by projecting one side perpendicularly across the other strip; the long diagonal is twice the side times $\cos(\theta/2)$.

If $\theta<\alpha$, the long diagonal exceeds the diameter $2$ and at most three vertices lie inside the disk. If $\theta<\beta$, each side also exceeds $2$. No three vertices can then lie inside the disk, since any three include an adjacent pair. Parallel strips have no transverse crossings, so both loss bounds also hold at $\theta=0$. Each pair closer than $\alpha$ therefore costs at least one crossing, and each closer than $\beta$ costs at least one additional crossing.

For $t\in\{\alpha,\beta\}$, put $b_t=\lfloor\pi/t\rfloor$. Join the $n$ strips by an edge when their directions have distance at least $t$. In any clique of at least two, the circular gaps between cyclically consecutive directions must each be at least $t$. Their sum is $\pi$, so there are at most $b_t$ vertices in a clique. By Turán's theorem, the number of missing edges is at least
$$
L(n,b_t)=(b_t-r)\binom q2+r\binom{q+1}{2},\qquad n=b_t q+r,\quad 0\le r<b_t.
$$
Indeed the extremal graph has $b_t$ parts of sizes $q$ or $q+1$, with missing edges within each part. Counting disk cells by inserting chords gives
$$
m(n,d)\le 1+2n+4\binom n2-L(n,b_\alpha)-L(n,b_\beta).
$$
This count of pair incidences still gives an upper bound with coincident chords, multiple crossings, or boundary crossings. For fixed $d$, $L(n,b)=n^2/(2b)+O(n)$, and therefore
$$
\limsup_{n\to\infty}\frac{m(n,d)}{n^2}
\le 2-\frac1{2b_\alpha}-\frac1{2b_\beta}<2.
$$

At $d=9/10$, the inequalities $\sin(\pi/7)<\pi/7<22/49<9/20<\sin(\pi/6)$ give $\pi/7<\beta<\pi/6$, hence $b_\alpha=3$ and $b_\beta=6$. For $n=13$ the two balanced partitions have sizes $5,4,4$ and $3,2,2,2,2,2$, forcing $22+8$ missing crossings and at most $339-30=309$ cells of any kind. The same calculation also gives
$$
m(16,9/10)\le513-35-14=464<481=m(16,1/16),\qquad
m(24,9/10)\le1153-84-36=1033<1105=m(24,1/24).
$$

**An elementary count at $n=24$.** The original 24-strip example also works without Turán's theorem. Divide the unoriented directions into four intervals of length $\pi/4<\alpha$. By convexity of the binomial coefficient at least $4\binom62=60$ pairs occupy the same interval, losing at least one crossing apiece. Thus there are at most $1153-60=1093$ disk cells at width $9/10$, already fewer than the 1105 covered cells at width $1/24$.

**Growth with the number of strips.** For a uniform lower bound, arrange $k=\lfloor n/2\rfloor$ vertical and $n-k$ horizontal strips, with their left boundaries and bottom boundaries at distinct coordinates in $[0,\varepsilon]$. Include zero in both lists and choose $\varepsilon<\min(d,1-d,1/3)$. Every supporting line cuts the disk. The consecutive gaps between left boundaries and bottom boundaries give $(k-1)(n-k-1)$ bounded rectangular cells in the first vertical strip for $n\ge4$. All these rectangles are within the disk, and no right or top boundary cuts any of them. Together with the universal upper bound this gives $m(n,d)=\Theta(n^2)$ uniformly for $0<d<1$. The exact maximum for arbitrary widths remains undetermined.

## Limit and verification

The companion note proves that the limiting coefficient exists for every fixed width and determines it for centered strips. [Fixed-width limit](fixed-width-limit.md)

Run `python check_chord_width.py` to reproduce the finite checks for 13, 16 and 24 strips with integer arithmetic. OpenAI Codex assisted with these proofs and the computational verification. [Python checker](check_chord_width.py)
