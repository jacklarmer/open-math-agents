# Exact maximum for centered strips in a disk

Let $F_n(d)$ be the largest number of cells covered by at least one of $n$ strips of width $0<d<1$ in the unit disk, when every strip has its midline through the center. A cell is a connected region left by the boundary chords of all strips. The original question by Penelope Benenati allows translated strips as well. The earlier fixed-width analysis gave the limiting centered density and an exact centered formula for sufficiently large $n$. Here we determine $F_n(d)$ for every positive integer $n$. [Original question](https://mathoverflow.net/questions/386159/maximum-number-of-regions-in-a-disk-partitioned-by-pairs-of-parallel-chords) · [Earlier fixed-width analysis](https://github.com/jacklarmer/open-math-agents/blob/db7b6ab2033c16591e8b01494c1eaf3bbbdb84d1/research/mo-386159-strip-width/fixed-width-limit.md)

Set

$$
\alpha=2\arcsin(d/2),\qquad L=\pi/\alpha,\qquad r=\lceil L\rceil-1 .
$$

Thus $3\le r<L\le r+1$. Divide $n$ into $r$ nonnegative integers $b_1,\ldots,b_r$ differing by at most one. Put

$$
S(n)=\sum_{i=1}^r\binom{b_i}{2}+\min(n,r).
$$

**Theorem.** For all $n\ge1$,

$$
F_n(d)=1+2n^2-2S(n)+
\begin{cases}
2,& n=2r+1\ \text{and}\ L>r+\tfrac12,\\
0,& \text{otherwise}.
\end{cases}
$$

For example, take $d=2\sin(\pi/8)$, so $L=4$ and $r=3$. Seven equally spaced midlines give **85** covered cells. Three balanced clusters give 83. At the other endpoint $L=7/2$ the maximum for seven strips is **83**.

## From chords to a circular graph

We may use distinct midlines. A repeated centered strip has exactly the same chords as its first copy, and replacing that copy of the redundant strip with a fresh direction can only subdivide existing covered regions or cover more of the disk.

Represent the unoriented midlines by points on the direction circle of circumference $\pi$. Two directions are *close* if their shorter angular distance is at most $\alpha$. Let $G$ be the simple graph joining close pairs, let $B$ be its number of edges, and let $h$ count the gaps between cyclically consecutive directions whose lengths are strictly greater than $\alpha$. For one direction the sole gap has length $\pi$.

We claim the number of covered cells of this configuration is

$$
1+2n^2-2(B+h). \tag{1}
$$

Every boundary line is tangent to the circle of radius $d/2$. At any intersection of boundary lines only two distinct tangents of that circle can pass through the point. For distinct midlines at angle $0<\theta\le\pi/2$, the four intersections of their boundary lines lie in two opposite pairs, with distances from the center $(d/2)/\cos(\theta/2)$ and $(d/2)/\sin(\theta/2)$. These follow by resolving along the two angle bisectors. The first pair is always inside the open unit disk. The second pair is inside exactly when $\theta>\alpha$. There are consequently $4\binom n2-2B$ interior crossings. Each chord splits one existing cell plus one additional cell per earlier interior crossing on that chord, by convexity. This yields $1+2n+4\binom n2-2B$ cells. Intersections on the rim introduce no additional split.

An uncovered point determines a side of every midline. Within any resulting angular sector its uncovered part is convex, an intersection of the disk with chosen exterior half-planes. At radius one a point is strictly beyond every strip exactly when its angular distance from every midline is greater than $\alpha/2$. In each gap of size $\delta$ the greatest such distance to the nearest midline is $\delta/2$. A strict solution persists just inside the disk, and any uncovered point can be continued outward along its ray. Thus each of the $h$ wide projective gaps gives two opposite uncovered cells. Distinct lifted sectors have distinct sign vectors and hence give distinct cells. Subtracting $2h$ proves (1).

An independent set of $G$ contains at most $r$ directions. For two or more pairwise nonclose directions every gap in their own cyclic ordering exceeds $\alpha$. The gaps sum to $\pi$, giving the strict bound on their number. In particular the endpoint $L\in\mathbb Z$ gives $r=L-1$.

## Cluster configurations and the small cases

Place $\min(n,r)$ distinct cluster centers equally around the direction circle. Their separation is greater than $\alpha$ whenever there are at least two. Place $b_i$ distinct directions in a sufficiently narrow interval at the $i$th occupied center. The graph consists of disjoint cliques of these sizes, and the gaps between different clusters are precisely the wide gaps. This gives $B+h=S(n)$, also for $n=1$.

For $3\le n\le2r$, each of the $n-h$ short gaps supplies a distinct close pair, so $B+h\ge n$. The balanced part sizes in this range are at most two, giving $S(n)=n$. For $n=1$ there is one covered cell. For $n=2$ at least one gap is wide because $2\alpha<\pi$. If both gaps are wide then $B=0$, and if only one is wide then $B=1$. Thus $B+h=2$ in either case. These arguments establish the theorem throughout $n\le2r$.

## A configuration with a wide gap

We now show that $B+h\ge S(n)$ whenever $n\ge r$ and $h>0$. Cut the circular list at a wide gap and process the directions in linear order. Start a group at the first remaining direction, and include all subsequent directions within forward distance $\alpha$ from that group start. Repeat until the list is exhausted. Each group is a clique of $G$. Consecutive group starts are separated by more than $\alpha$, including across the cut because the cut gap itself is wide. Thus the starts are pairwise nonclose and there are at most $r$ groups. If necessary split groups to obtain exactly $r$ nonempty cliques.

There are at least $\sum_i\binom{b_i}{2}$ edges internal to these cliques, since the sum of the within-group binomial coefficients is minimized by balanced sizes. The cyclic sequence of group labels changes at least $r$ times: every nonempty label begins at least one run. Each change either traverses a wide gap or gives a close edge between different groups. Each of the latter edges is counted once because $n\ge r\ge3$. The number of between-group edges plus $h$ is therefore at least $r$. Adding these bounds gives $B+h\ge S(n)$.

## The connected graph when every gap is short

For $n>2r$ and $h=0$, the graph $G$ contains the cycle of successive directions, so it is connected. We proceed by induction on $n$, starting from the small cases. Put

$$
q=\left\lfloor\frac{n-1}{r}\right\rfloor .
$$

Passing from $n-1$ to $n$ in the balanced partition adds a vertex to a part of size $q$, so $S(n)-S(n-1)=q$.

First suppose $G$ is not an odd cycle. It has a vertex of degree at least $q+1$. Indeed, if $G$ is complete this follows from $r\ge3$. Otherwise Brooks's coloring theorem gives $\chi(G)\le\Delta(G)$ for this connected graph. Each color class has size at most $r$ by the independence bound. Thus $\Delta(G)\ge\lceil n/r\rceil=q+1$. [R. L. Brooks, “On colouring the nodes of a network” (1941)](https://doi.org/10.1017/S030500410002168X)

Delete a vertex of maximum degree. The resulting configuration has $B'=B-\Delta(G)$ close pairs and at most one wide gap, since only the two gaps adjacent to the deleted point merge. If it has one wide gap, the preceding section gives $B'+1\ge S(n-1)$. If it has none, induction gives $B'\ge S(n-1)-1$, allowing the one-unit improvement in the asserted exceptional case. In both cases,

$$
B\ge S(n-1)-1+(q+1)=S(n).
$$

It remains to consider an odd cycle. Its independence number is $\lfloor n/2\rfloor$, at most $r$. Since $n>2r$, this forces $n=2r+1$. The cycle already contains the $n$ successive edges, so every pair at cyclic separation two is nonclose. Write $\delta_i$ for the successive angular gaps. Then $\delta_i+\delta_{i+1}>\alpha$ for every $i$. Summing yields $2\pi>n\alpha$, or $L>r+1/2$.

Conversely, when $L>r+1/2$ and $n=2r+1$, take equally spaced directions. Their gap $\pi/n$ is at most $\alpha$ and their second-neighbor separation $2\pi/n$ is strictly greater than $\alpha$. Every other nonadjacent pair is at least as far apart. Hence $G$ is exactly an odd cycle and $h=0$. Here $B=n=2r+1$, while the balanced sizes $3,2,\ldots,2$ give $S(n)=2r+2$. This improves the cluster count by exactly two covered cells. Every other configuration satisfies the cluster bound by the preceding alternatives. This completes the induction and proves the theorem.

For the seven-direction example the close graph has seven edges. The seven adjacent pairs contribute two interior crossings each, and the other fourteen pairs contribute four each, giving 70 crossings in total. All gaps are short, so the $1+14+70=85$ cells are covered.

## Relation to earlier graph theory

Bougard and Joret previously determined the minimum number of edges in a 2-connected graph of given order and independence number, including the odd-cycle exception. In the case $h=0$, $G$ contains its cyclic Hamilton cycle. Keeping that cycle while deleting other edges one at a time can raise the independence number from its initial value to exactly $r$ when $n>2r$: each deletion increases it by at most one, and the cycle has independence number $\lfloor n/2\rfloor\ge r$. The graph stays 2-connected. Their Proposition 6(a) now gives $B\ge S(n)$ for $n>2r+1$ and $B\ge S(n)-1$ for $n=2r+1$. In the latter case equality forces $G$ itself to be the cycle, since it already has its $n=S(n)-1$ cyclic edges. The angle test above determines exactly when a strip arrangement realizes this graph. The induction using Brooks's theorem provides a direct proof in the disk setting. [Nicolas Bougard and Gwenaël Joret, “Turán's Theorem and k-Connected Graphs,” Proposition 6 (2008)](https://gjoret.be/papers/turan.pdf)

## Reproducing the finite checks

Run [check.py](check.py) with Python 3. It checks 49,928 configurations on rational angular meshes for four thresholds and up to nine directions. A second count uses interlacing chord endpoints and the boundary arcs of uncovered cells to check the mesh maximizers and the explicit extremal constructions. In particular it verifies the strict switch at $L=7/2$. The proof above covers directions on the entire circle.
