# Dimension seven is the first hypercube where the indegree bound fails

The maximum number of vertices of indegree at least six in $Q_7$ is **72**. The edge-count bound is $\lfloor 448/6\rfloor=74$. The proof of the exact optimum below is computer-free. A separate finite calculation excludes 146 vertices of indegree at least seven in $Q_8$, whose 1,024 edges give $\lfloor1024/7\rfloor=146$. This answers the hypercube question in [MathOverflow 498438](https://mathoverflow.net/questions/498438/extremal-regular-bipartite-directed-graph).

## Reduction to one side of the cube

Write $W$ for a proposed set of vertices of indegree at least $d-1$ in $Q_d$, and $D$ for its complement. Such an orientation exists exactly when the induced graph on $W$ is a pseudoforest, meaning that each component has at most one cycle. Indeed, each vertex of $W$ has outdegree at most one. Each component induced on $W$ therefore has at most as many edges as vertices. Conversely, orient trees toward a root. In a unicyclic component, orient its cycle cyclically and its other edges toward the cycle. Direct every edge from $D$ to $W$ at the boundary. This gives every vertex of $W$ outdegree at most one.

Suppose $|W|=\lfloor d2^{d-1}/(d-1)\rfloor$. At most $r=d2^{d-1}\bmod(d-1)$ edges can have their head in $D$, so $D$ spans at most $r<d$ edges. Some coordinate direction therefore has no edge internal to $D$.

Partition the vertices into matching pairs along that coordinate. Each pair has one or two vertices of $W$. Contract the edge in every two-vertex pair of $W$, keeping parallel edges. Contraction preserves the number of components and the number of edges minus the number of vertices in each component, hence preserves the pseudoforest condition in both directions.

The pairs are indexed by the vertices of $Q_{d-1}$. Two adjacent pairs retaining both vertices give two parallel edges after contraction. A two-vertex pair and an adjacent one-vertex pair give one edge. Two one-vertex pairs can give one edge or none. Now move the winner in every one-vertex pair to its even-parity endpoint. Edges between these one-vertex pairs disappear; all other edge multiplicities after contraction persist. The contracted graph remains a pseudoforest after these deletions. Expanding its contracted vertical edges proves that the new set $W$ still induces a pseudoforest. This set has its original size and includes the entire even side.

## What the extra vertices can look like

Write $v=2^{d-1}$. A set $W$ of the target size containing an entire parity class must contain $s=\lfloor v/(d-1)\rfloor$ extra vertices of the other class. Call those extra vertices centers. Centers at distance two have exactly two common neighbors and give a four-cycle in $W$. A center with two distance-two partners gives two distinct cycles in one component. Therefore the centers form singles and distance-two pairs, with all centers in different groups at distance at least four. Conversely such groups give a pseudoforest, since each component with centers is a star or two overlapping stars with exactly one cycle.

Thus each single occupies $d$ vertices on the full side, each pair occupies $2d-2$, and the occupied sets of distinct groups must be disjoint. In $Q_7$, ten centers are required. If there are $b$ pairs, the occupied count is $70-2b\le64$, so $b=3,4,5$. In $Q_8$, eighteen centers are required and $144-2b\le128$, so $b=8,9$.

## At most eight centers on the full side of $Q_7$

Consider a set of centers in one parity class such that each center has at most one other center at distance two. We show that it has size at most eight. If no two centers are at distance two, nine centers would have pairwise Hamming distances at least four. Their total distance over unordered pairs would be at least $4\binom92=144$. Each of seven coordinates contributes at most $4\cdot5=20$, giving at most 140.

Otherwise a cube isometry places two centers at $0000000$ and $1100000$. Both have used their only distance-two partner. Group the other centers by their first two bits, denoting the prefix classes $00,11,01,10$ by $A,B,C,D$, respectively. Describe each center by the set of zero positions among its last five bits. In $A,B$ this set must be a singleton, by parity and distance from the fixed pair. In $C,D$ it is empty or a two-element set.

Within $A$ and within $B$ every two labels give centers at distance two, so each class has size at most two. Within each of $C,D$, two different two-element labels give centers at distance two precisely when they intersect. The empty label gives a center at distance two from every other center in its class. Regard the two-element labels as edges on a set of five elements. Each such edge meets at most one other, so every nontrivial component is a single edge or a two-edge path. Thus $C,D$ each have size at most three. A class of size three must consist of a two-edge path and a disjoint edge, using all five labels. A singleton label from $A$ or $B$ is at distance two from exactly those two-element centers in $C,D$ whose labels contain it, and from every empty-label center in $C,D$.

Suppose $C$ has size three. Its path edges already meet each other, so singleton labels in $A,B$ must be endpoints of its isolated edge. That edge can meet at most one singleton center, giving $|A|+|B|\le1$. If both $C,D$ have size three, any such singleton meets an edge in each, which is impossible. Thus this case gives at most six further centers. The same argument applies if $D$ has size three.

Otherwise $C,D$ each have size at most two. Seven further centers would require $|A|+|B|\ge3$. If this sum is four, the four singleton centers already have partners within their classes. Their labels must be distinct, since matching labels in $A,B$ are also at distance two. Neither an empty nor a two-element label in $C,D$ can avoid all four. If the sum is three, interchange $A,B$ as needed so that $A$ has the pair of distinct labels $i,j$, and $B$ has one label $\ell$. The label $\ell$ is distinct from $i,j$, whose centers already have partners. To reach seven further centers, $C,D$ both need size two. Each label in $C$ must be a two-element subset of the three labels other than $i,j$. Its two edges therefore meet and cover those three labels. The singleton $\ell$ meets an edge of $C$ that already has a partner, a contradiction. This proves the eight-center bound.

## Exact optimum on $Q_7$

If at least 73 vertices qualified, choose 73 of them as $W$. Then $D$ spans at most $448-6\cdot73=10$ edges. Among the seven coordinate directions, some direction has at most one edge internal to $D$. Apply the same contraction argument along it, allowing one **empty pair** if both vertices belong to $D$. Such a pair contributes no vertex or edge to the contracted graph. Moving singleton winners to the even side again preserves the pseudoforest condition.

If there is no empty pair, there are nine odd centers, which the eight-center bound excludes. Otherwise the even side is full except for one hole, which an even translation places at the zero word, and there are ten odd centers. Let $q$ count the centers adjacent to zero. The weight-two words corresponding to the pairs among these $q$ unit vectors subdivide all the edges of a complete graph $K_q$. For $q\ge4$, this would put several cycles in a single component, so $q\le3$.

If $q\le2$, discard one of the neighbors of zero if necessary so that at most one remains. Restoring zero adds a vertex of degree at most one, hence preserves the pseudoforest. At least nine odd centers would then coexist with the full even side.

For $q=3$, permute coordinates so that the unit-vector centers occupy the first three positions. Their subdivided triangle is a six-cycle. Every further center must be at distance at least four from all three: at distance two it would give a distinct four-cycle through a unit-vector center (both common neighbors are present, since the further center has weight at least three). A further center has weight three, five, or seven. A weight-three word must use three of the remaining four coordinates. All such words have pairwise distance two, so at most two may occur. A weight-five word is specified by the pair of omitted coordinates. Intersecting pairs give centers at distance two, so the selected pairs on seven labels are disjoint single edges and two-edge paths. They number at most $\lfloor2\cdot7/3\rfloor=4$. If the weight-seven word occurs, it is at distance two from every weight-five word, so at most one of those may occur. Thus at most six further centers can occur in all, although ten total centers would require seven further centers. This rules out 73 winners.

To obtain 72, use the full odd side and the eight even words generated over $\mathbf F_2$ by the seven-bit masks $15,51,85$. All seven nonzero words in their span have weight four. The eight centers consequently have disjoint neighborhoods, and the induced graph is a union of stars and isolated vertices. The pseudoforest orientation above gives all 72 vertices indegree at least six. This lower bound also follows from the known maximum induced forest size of 72 in $Q_7$. The upper bound above allows a cycle in each component. [*Decycling Bipartite Graphs*, Table 4](https://jgaa.info/index.php/jgaa/article/download/paper567/2402/2209)

## Finite verification

By a cube isometry, the centers may be taken as even words and a first pair fixed to the words 0 and 3, in binary notation. Indeed, translate one center to zero and permute the two differing coordinates to the lowest two positions. Enumerate one row for each possible single neighborhood, one for the union of neighborhoods of each distance-two pair, and one for each individual vertex that may be left unused.

After fixing the first pair, choose an uncovered vertex. Every completion uses exactly one available row containing this vertex. Branch over all such rows with a positive remaining quota, deleting intersecting rows and decrementing that quota. If a vertex has no available row, the branch is impossible. At a leaf require every vertex to be covered and all quotas to be zero. This is exhaustive by induction on the number of uncovered vertices. The checker chooses the uncovered vertex with the fewest available rows.

| Cube | Pairs | Singles | Unused vertices | Search nodes | Completions |
|---|---:|---:|---:|---:|---:|
| $Q_7$ | 3 | 4 | 0 | 157 | 0 |
| $Q_7$ | 4 | 2 | 2 | 984 | 0 |
| $Q_7$ | 5 | 0 | 4 | 1,460 | 0 |
| $Q_8$ | 8 | 2 | 0 | 1,951 | 0 |
| $Q_8$ | 9 | 0 | 2 | 15,068 | 0 |

Consequently $Q_7$ has at most 73 vertices of indegree at least 6, and $Q_8$ has at most 145 vertices of indegree at least 7. These upper bounds suffice to disprove attainment.

## Why dimension seven is first

For $k\le d/2$, orient half the coordinate matchings (rounding down) toward the even side and the rest toward the odd side. All vertices qualify. For $d/2<k\le d$ and $k\mid d2^{d-1}$, the star-decomposition theorem of Bryant, El-Zanati, Vanden Eynden, and Hoffman attains the bound. Orient each star toward its center. As $2k>d$, centers are distinct. [*Star Decompositions of Cubes*](https://doi.org/10.1007/s003730170054)

The only remaining pairs in dimensions at most six are $(4,3),(5,3),(6,5)$. For $(4,3)$, start with every edge directed toward the even side. Choose two antipodal odd vertices, whose neighborhoods are disjoint, and reverse three edges at each. All eight even vertices and the two chosen odd vertices have indegree at least three.

For $(5,3)$, represent vertices by integers with five binary digits. Orient edges toward the endpoint of greater weight, with six exceptions and their cyclic coordinate rotations. For each ordered pair below direct the edge toward its first vertex:

$$
(0,1),\quad(3,11),\quad(5,21),\quad(11,15),\quad(11,27),\quad(15,31).
$$

This gives 25 vertices of indegree 3, one of indegree 5, and six of indegree 0. The 26 qualifying vertices attain the bound.

For $(6,5)$, include the entire odd side and six even centers in three pairs, using six-bit integer labels:

$$
\{0,3\},\qquad \{29,45\},\qquad \{54,58\}.
$$

Each pair is at distance two and the Hamming distance across pairs is at least four. The induced pseudoforest construction gives $32+6=38$ qualifying vertices, attaining $\lfloor192/5\rfloor=38$.

At dimension seven, threshold five also attains its bound of 89, by the supplied orientation mask certificate. The other thresholds there follow from the matching and star-decomposition constructions. Threshold six is therefore the unique failure in the first failing dimension.

Run `python verify.py` to repeat the finite calculations using the Python standard library. The checker also exhausts the cases with two or three centers adjacent to the missing even vertex, checks the 72-vertex construction, and verifies orientations for the positive small cases edge by edge. Each mask has bit $i$ set exactly when the edge in dimension $i$ points into that vertex. OpenAI Codex assisted with the proof and the finite verification. [Verification script](verify.py)
