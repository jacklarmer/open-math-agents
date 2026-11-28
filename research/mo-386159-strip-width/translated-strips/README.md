# Eight translated strips can cover more cells than any eight centered strips

Eight strips of width $4/5$ in the unit disk can cover **110 cells** of the arrangement formed by their boundary chords. If all eight midlines pass through the center, the maximum is **109**. This strict improvement persists on a closed interval of widths. Throughout that interval eight is the first strip count at which translations help. Translations also improve the leading quadratic coefficient on intervals beginning at infinitely many critical widths.

The underlying problem of Benenati permits the strips to move. Let $F_n(d)$ denote its maximum for width $d$, and $c(d)=\lim_{n\to\infty}F_n(d)/n^2$. The existence of this limit was proved in an earlier note. With all strips centered, the coefficient is $2-1/r$, where $\alpha=2\arcsin(d/2)$ and $r=\lceil\pi/\alpha\rceil-1$. [Original question](https://mathoverflow.net/questions/386159/maximum-number-of-regions-in-a-disk-partitioned-by-pairs-of-parallel-chords) · [Existence and centered coefficient](https://github.com/jacklarmer/open-math-agents/blob/db7b6ab2033c16591e8b01494c1eaf3bbbdb84d1/research/mo-386159-strip-width/fixed-width-limit.md) · [Exact finite centered maximum](https://github.com/jacklarmer/open-math-agents/tree/ef05b74c269a4ee9f3e171d2d49c4457220fdbbd/research/mo-386159-strip-width/centered-exact)

## A construction at every critical width

**Theorem.** For each integer $t\ge4$, set $d_t=2\sin(\pi/(2t))$. At $d_t$ and on some interval immediately to its right,

$$
c(d)\ \ge\ 2-\frac{3}{3t-2}\ >\ 2-\frac{1}{t-1}.
$$

On a sufficiently short such interval the rightmost quantity is the centered coefficient. For $t=4$ the lower bound is $17/10$, and an explicit construction proves it across the entire interval $2\sin(\pi/8)\le d\le21/25$.

**Proof.** First take $\alpha=\pi/t$, $a=d_t/2=\sin(\alpha/2)$. A strip with unit normal $v$ and signed offset $h$ has boundary equations $v\cdot x=h\pm a$. Use normals with arguments $0,g,\ldots,(t-1)g$, where $g=\alpha+\varepsilon$ and $\varepsilon>0$ is small. Use the same offset $h=K\varepsilon$ for each of these oriented normals, with a fixed $K>(t-1)\cos(\alpha/2)/2$.

For any consecutive pair other than the last-first pair, use the angle bisector and its perpendicular as coordinate axes. The two intersections farthest from the center in the centered arrangement have squared norm

$$
\frac{h^2}{\cos^2(g/2)}+\frac{a^2}{\sin^2(g/2)}.
$$

At $\varepsilon=0$ this is one. Its derivative there is $-\cot(\alpha/2)<0$; the term in $h^2$ has zero derivative. The two other intersections, at distances $|h\pm a|/\cos(g/2)$, are strictly inside for small $\varepsilon$. Thus all four crossings lie inside the disk.

For the last-first pair, reverse the sign of one normal to represent the acute angle $\theta=\alpha-(t-1)\varepsilon$. The two offsets in these coordinates are $h$ and $-h$. The distances of the two long-diagonal corners are $|a-h|/\sin(\theta/2)$ and $(a+h)/\sin(\theta/2)$. The first is below one since

$$
\sin(\theta/2)=a-\tfrac12(t-1)\cos(\alpha/2)\,\varepsilon+O(\varepsilon^2).
$$

The second exceeds one. The two short-diagonal corners start strictly inside and stay inside by continuity. For nonconsecutive pairs the smaller acute angle at $\varepsilon=0$ is strictly above $\alpha$, so all four crossings remain inside. This gives exactly one pair of directions with three crossings and four crossings between any other distinct directions. Every comparison is strict after $\varepsilon$ is chosen. The same configuration therefore works on an open interval of strip widths containing $d_t$.

Replace each direction by a narrow cluster of distinct nearby directions with the same signed offset. Each pair in the same cluster has two crossings inside: the intersections of the nearly coincident boundary lines are near distances $|h\pm a|<1$, while the other two crossings recede beyond the disk. Every cross-cluster pair retains its prescribed interior crossings by continuity. Directions can be chosen to avoid triple intersections. After finitely many lines have been chosen, each of their intersection points permits only finitely many new normal directions whose boundary would hit it.

Let $w_i$ be the limiting fraction of the $n$ strips assigned to cluster $i$. With $\sum_i w_i=1$, the number of interior crossings divided by $n^2$ tends to

$$
2-\sum_i w_i^2-w_1w_t .
$$

All strips contain the origin in their interior, so an uncovered point lies in one of at most $2n$ sectors distinguished by the signs of $v_i\cdot x$. For a fixed sign vector its uncovered part is convex. Hence at most $2n$ cells are uncovered, and the crossing count gives the same leading coefficient for covered cells. Set $w_1=w_t=2/(3t-2)$ and each other $w_i=3/(3t-2)$. These weights sum to one and give the claimed loss $3/(3t-2)$. One can obtain them by fixing $x=w_1+w_t$, minimizing the two endpoint contributions at equal weights, then minimizing $3x^2/4+(1-x)^2/(t-2)$.

## Rational coordinates and the first finite separation

Let $R$ rotate the plane by $g$ with $(\cos g,\sin g)=(341,420)/541$. Use the four normals $R^j(1,0)$ for $0\le j<4$ and the common offset $19/100$. For every half-width $a\in[3/8,21/50]$, the checker exhibits four interior crossings for every pair of distinct directions except the last-first pair, where it exhibits three. Indeed each crossing is affine in $a$, so its squared norm is convex and checking each of the two rational endpoints suffices. The greatest endpoint squared norm among these certified crossings is $55048373/55125000<1$. Clustering with weights $(1/5,3/10,3/10,1/5)$ proves $c(d)\ge17/10$ on this interval of half-widths. The centered coefficient is $5/3$ throughout the stated interval of widths $[2\sin(\pi/8),21/25]$.

For the finite examples use the same offset and replace the normal of each cluster of size $m$ by its rotations through $k\delta$ for $0\le k<m$, where $\delta=2\arctan(1/10000)$. All normals have rational coordinates. The first four numeric columns below apply throughout $3/4\le d\le21/25$. The centered comparison applies throughout $2\sin(\pi/8)\le d\le21/25$.

| Strips in the four clusters | Interior crossings | Disk cells | Uncovered | Covered | Centered maximum |
|---|---:|---:|---:|---:|---:|
| $(2,2,2,2)$ | 100 | 117 | 7 | **110** | 109 |
| $(2,3,2,2)$ | 128 | 147 | 7 | **140** | 139 |
| $(2,3,3,2)$ | 160 | 181 | 7 | **174** | 171 |

The checker certifies every cell count in the table with rational arithmetic. For each pair of nonparallel supporting lines, their intersection moves along a segment as $a$ runs over $[3/8,21/50]$. For crossings inside the disk it checks both ends of the segment. For every other crossing it checks that the point of the segment nearest the origin has squared norm greater than one. To exclude triple crossings it substitutes this affine intersection into every possible third supporting line. No resulting linear equation in $a$ has a root in the interval. The number of disk cells is then one plus the number of boundary chords plus the number of interior crossings.

For each uncovered cell, choose the exterior half-plane of each strip containing that cell. The corresponding closed half-planes intersect in a convex set $P$. If nonempty, $P$ has a nearest point to the origin. All its exterior half-planes exclude the origin, so that point is either the perpendicular foot on one supporting line or an intersection of two supporting lines. The checker tests the rational candidates with squared norm less than one and records every feasible sign vector. Every such candidate can be scaled slightly outward to make all inequalities strict while staying in the disk, because $|h|<a$ makes every right-hand side positive in outward-normal form. Each feasible sign vector gives exactly one uncovered cell. For each sign vector, increasing $a$ shrinks its feasible set. There are seven at both rational endpoint widths for each row, so there are seven throughout.

On the comparison interval,
$$
\tfrac72<\frac{\pi}{2\arcsin(d/2)}\le4 .
$$
Indeed $21/50<\sin(\pi/7)$, as follows from $\pi/7>7/16$ and $\sin(7/16)\ge 7/16-(7/16)^3/6>21/50$. The exact centered formula has $r=3$ throughout this interval. For $n=8,9,10$ the respective balanced part sizes are $(3,3,2),(3,3,3),(4,3,3)$, giving the centered column. For $n\le6$ the same formula gives $1+2n(n-1)$, and the exceptional seven-strip case also gives this value. This equals the universal upper bound for unrestricted strips. Thus every width in the comparison interval first admits an improvement by translation at **eight strips**. The table gives lower bounds for the unrestricted maxima at $n=8,9,10$. [Exact rational checker](check.py) · [Universal upper bound](https://github.com/jacklarmer/open-math-agents/blob/db7b6ab2033c16591e8b01494c1eaf3bbbdb84d1/research/mo-386159-strip-width/README.md)

