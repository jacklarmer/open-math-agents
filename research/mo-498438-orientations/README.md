# The power-of-two part size guarantees the orientation bound exactly in degrees one through four

Hans asked whether every simple $d$-regular bipartite graph with $v=2^{d-1}$ vertices in each part can attain the elementary bound $\min(2v,\lfloor dv/k\rfloor)$ on the number of vertices of indegree at least $k$, for each integer $1\le k\le d$. This holds exactly for $1\le d\le4$. Every degree $d\ge5$ admits a connected counterexample at $k=d-1$. For $d=5,\ v=16,\ k=4$, the bound is 20 and the graph below has optimum **19**. [MathOverflow question 498438](https://mathoverflow.net/questions/498438/extremal-regular-bipartite-directed-graph)

## The 32-vertex example

Construct two bipartite graphs, writing $L_i,R_i$ for the left and right vertices in each.

* In block $A$, use indices modulo 6 and join $L_i$ to all $R_j$ with $j\ne i$.
* In block $B$, use indices modulo 10 and join $L_i$ to $R_{i+s}$ for $s=0,1,2,3,4$.

Delete $L^A_5R^A_4$ and $L^B_9R^B_9$. Insert $L^A_5R^B_9$ and $L^B_9R^A_4$. The switch preserves all degrees and bipartiteness. Each block retains a spanning cycle formed by the edges of shifts 1 and 2. The two new edges join those cycles. The resulting simple connected graph has 16 vertices in each part, all of degree 5, and 80 edges.

If 20 vertices had indegree at least 4, they would use all 80 incoming edges, so the indegree of each vertex would lie in $\{0,4\}$. The sum of indegrees over $A$ would then be divisible by 4. Block $A$ has 29 internal edges, each contributing 1 to that sum. Its two boundary edges contribute 0, 1, or 2 more. The possible totals are 29, 30, and 31. This proves the upper bound of 19.

To attain 19, direct four edges toward each of the three left vertices in the table, using the indicated right vertices as tails. Direct all other edges toward the right.

| Head | Tails in the same block |
|---|---|
| $L^A_0$ | $R^A_1,R^A_2,R^A_3,R^A_4$ |
| $L^B_0$ | $R^B_0,R^B_1,R^B_2,R^B_3$ |
| $L^B_5$ | $R^B_5,R^B_6,R^B_7,R^B_8$ |

The twelve tails are distinct. Each right vertex therefore retains at least four incoming edges. All 16 right vertices and the three specified left vertices qualify. The indegree distribution is 13 vertices of indegree 0, 15 of indegree 4, and four of indegree 5.

## A counterexample for every degree at least five

Fix $d\ge5$, $k=d-1$, and $v=2^{d-1}$. Put

$$
t=\left\lfloor\frac{v-d}{d+2}\right\rfloor,\qquad h=v-t(d+1).
$$

Use $t$ blocks with $d+1$ vertices on each side and a further block, the hub, with $h$ vertices on each side. Since $h\ge d+t$, every block has room for $d$ distinct shifts. In a block of side size $n$, take the edges $L_iR_{i+s\bmod n}$ for $0\le s<d$. Pair one shift-2 edge in each small block with a distinct shift-2 edge in the hub and exchange the right endpoints of each pair. This produces a simple $d$-regular bipartite graph. Shifts 0 and 1 give a spanning cycle in every block, and each small block is joined to the hub, so the graph is connected.

For any orientation write $a_x$ for the indegree of $x$, $W$ for the number of qualifying vertices, and $w_x=a_x-k\mathbf1_{\{a_x\ge k\}}$. Each $w_x$ is nonnegative and their total is $dv-kW$. Within a small block there are $d(d+1)-1$ internal edges and two boundary edges. Thus the sum of its indegrees is one of $d(d+1)-1,d(d+1),d(d+1)+1$. These are congruent to $1,2,3$ modulo $k$, respectively. The sum of the $w_x$ over this block has the same residue, so it is at least 1. The $t$ small blocks are disjoint, proving

$$
W\le\left\lfloor\frac{dv-t}{d-1}\right\rfloor.
$$

This is strictly below $\lfloor dv/(d-1)\rfloor$ whenever $t>dv\bmod(d-1)$. For $d=5,6$, the respective pairs $(t,dv\bmod(d-1))$ are $(1,0)$ and $(3,2)$. For all $d\ge7$, induction starting at $64\ge61$ gives $2^{d-1}\ge d^2+2d-2$. Indeed twice the right side exceeds $(d+1)^2+2(d+1)-2$ by $d^2-5$. Hence $t\ge d-1$, which exceeds every residue modulo $d-1$. Finally $k>d/2$, so the edge-count bound is the active one.

## The connected cubic case

For any finite simple graph $G$ of maximum degree at most three, the maximum number of vertices with indegree at least two equals

$$
\sum_{C}\left\lfloor\frac{|E(C)|}{2}\right\rfloor,
$$

where $C$ runs over the connected components. The upper bound follows by counting incoming edges in each component. To attain it, first consider a connected component with an even number of edges. Root a spanning tree, orient the other edges arbitrarily, and process the nonroot vertices from the leaves upwards. The edge to the parent can be directed to make the current indegree even. The sum of the indegrees is even, so the root has even indegree as well. As the maximum degree is three, every indegree is 0 or 2 and exactly half as many vertices qualify as there are edges.

In a component with an odd number of edges, delete one cycle edge if there is a cycle, or one pendant edge if the component is a tree. Every resulting component has an even number of edges. Apply the preceding construction and restore the deleted edge in either direction. All previous qualifying vertices still qualify, attaining the bound. In particular the original global bound holds at $d=3,k=2$ precisely when at most one component has an odd edge count.

## Degrees one through four

Two constructions apply in every degree. At $k=d$, direct every edge toward the right to obtain $v$ qualifying vertices. At $k\le d/2$, decompose the regular bipartite graph into $d$ perfect matchings by repeated applications of Hall’s theorem. Direct $\lfloor d/2\rfloor$ of the matchings toward the left and the rest toward the right. All $2v$ vertices qualify. These constructions cover degrees one and two.

At $d=3,\ v=4$, each connected component of a simple cubic bipartite graph requires at least three vertices on each side. The graph is therefore connected, and the cubic formula above gives six qualifying vertices at $k=2$.

At $d=4,\ v=8$, only $k=3$ remains. Summing the sizes of the common neighborhoods of every unordered pair of left vertices gives $8\binom42=48$, by counting through right vertices. The average intersection size is $48/\binom82=12/7<2$. Choose a pair $x,y$ with at most one common neighbor. Each has at least three neighbors outside the other’s neighborhood. Choose three such neighbors of each vertex, giving six distinct right vertices. Initially orient all edges toward the right, then reverse the six chosen edges. Every right vertex retains at least three incoming edges, and $x,y$ each receive three. This attains $\lfloor32/3\rfloor=10$.

## Prior work and scope

Fedor Petrov asked about $d=3,k=2$ for general graphs in the discussion. Oleg Orlov explained the balanced orientation when $k\le d/2$. [Comments on the original question](https://mathoverflow.net/questions/498438/extremal-regular-bipartite-directed-graph)

Brendan McKay gave $2K_{3,3}$ as a disconnected counterexample, suggested connecting larger-degree examples by changing a few edges, and reported positive small tests for the connected cubic case. The switches above implement his suggestion and settle the separate condition $v=2^{d-1}$. The cubic formula is also a consequence of Kotzig’s classical characterization of connected graphs admitting an even orientation, as recalled by Bonisoli and Bonvicini. [McKay’s answer](https://mathoverflow.net/a/516118) · [Bonisoli and Bonvicini, *Even cycles and even 2-factors in the line graph of a simple graph*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i4p15/7133/)

The actual hypercube has additional structure. Buhler, Butler, Graham, and Tressler prove that $Q_d$ has an orientation with indegrees in $\{a,b\}$ whenever the two counting equations admit nonnegative integer multiplicities. Taking $a=0,b=k$ attains the bound on $Q_d$ whenever $d/2<k\le d$ and $k\mid d2^{d-1}$, including $d=5,k=4$. Hans also displayed such an orientation in the MathOverflow comments. The question about actual hypercubes for every threshold extends beyond this divisibility case and the constructions above. [Buhler et al., Theorem 1](https://mathweb.ucsd.edu/~ronspubs/11_03_hypercube.pdf) · [Morris’s correction and Hans’s example](https://mathoverflow.net/a/511295)

The divisible hypercube case also follows from the 2001 star decomposition theorem of Bryant, El-Zanati, Vanden Eynden, and Hoffman. When $k>d/2$, stars with $k$ edges in a decomposition have distinct centers. Orienting each star toward its center attains the desired count. [*Star Decompositions of Cubes*](https://doi.org/10.1007/s003730170054)

## Checking the finite example

Run `python verify.py` to check the edge list, regularity, connectivity, the cut, and an orientation attaining 19. [Python checker](verify.py)

The Lean kernel checks the finite example at degree five, including the upper bound for arbitrary orientations and a witness attaining 19. The all-degree classification is proved in the manuscript above. With Lean 4.33.1 and the Mathlib environment pinned by formal-conjectures commit `9097e2f9`, run `lake env lean Orientation.lean`. OpenAI Codex assisted with the construction, mathematical proof, and formal verification. [Lean proof](Orientation.lean)
