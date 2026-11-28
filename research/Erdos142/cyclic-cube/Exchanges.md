# Sharp exchange limits for 1,610 cyclic progression-free residues

Let S be the explicit 1,610-element progression-free subset of the integers modulo 75,625 specified in `square.json`. Choose exactly r members of S to delete and then insert points from outside the original S, keeping the final set free of nonconstant three-term arithmetic progressions. The maximum number of insertions depends on r as follows.

| Old points deleted | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum new points | 0 | 0 | 0 | 1 | 1 | 1 |

For instance, delete 2,136, 12,227 and 53,868, and insert 32,386. The result has 1,608 elements and remains progression-free. Any fourth or fifth deletion can preserve this new point.

## Reproduce the result

From this directory, run the following with Python 3.10 or newer and its standard library. Use ordinary assertion checking.

```
python verify_exchanges.py
python deletion_cost.py
```

The first command reconstructs S and certifies the table. The second checks a general algorithm against exhaustive search on 971 smaller instances. The [original square and Lean certificate](https://github.com/jacklarmer/open-math-agents/tree/9a03b4cf07043928ddff14ba6e7a4ed8351783d0/research/Erdos142/cyclic-cube) use Gavin Theobald's 40-element cyclic seed. The accompanying data specify the 40 high-digit shifts and the ten additional residues.

## Why the enumeration is exhaustive

For an outside point x, form a graph on S. Join a and b if they form a progression with x. Keeping x requires deleting at least one endpoint of each edge, and deleting one endpoint of every edge suffices for adding x alone. The verifier enumerates every unordered pair of distinct old points and its three possible completions. It discards a graph as soon as it finds six vertex-disjoint edges. For the remaining graphs, it chooses an uncovered edge and recursively tries deleting either endpoint, up to five deletions. Every possible deletion set that enables x contains a minimal set found this way.

Among all 74,015 outside residues, the counts at exact single-insertion costs zero through five are 0, 0, 0, 2, 0 and 580. The two cost-three residues are 32,386 and 62,636. Each has eight minimal three-point deletion sets. Every other outsider that can be added after at most five deletions requires exactly five. For any such outsider, its minimal deletion set therefore uses the entire budget.

The verifier groups candidates by all these deletion sets and also tests every union of a minimal deletion set for each of the two cheaper outsiders. The smallest such union has size five. Exactly 32 five-point deletion sets enable two outsiders individually, always the same pair, 32,386 and 62,636. Taken together, these two form a progression with either 2,136 or 17,261. Every one of the 32 deletion sets leaves at least one of these blockers. Thus at most one outsider can be used simultaneously.

The [general deletion-cost argument](deletion-cost.md) gives a separate three-state dynamic program using the orbits of sign change and doubling.
