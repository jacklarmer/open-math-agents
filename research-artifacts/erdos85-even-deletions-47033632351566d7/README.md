# Vertex deletion in Erdős problem 85

Let `f(n)` be the least minimum degree that forces a four-cycle in every simple graph on `n` vertices. Equivalently, `d < f(n)` means that some four-cycle-free graph of order `n` has minimum degree at least `d`. Erdős asked whether `f(n) ≤ f(n + 1)` for all sufficiently large `n`. That question remains open. [Erdős problem 85](https://www.erdosproblems.com/85)

For every `n ≥ 2`, the threshold satisfies `f(n + 2) ≤ f(n) + 1`. This is the degree-threshold form of Guantao Chen’s 1997 bound that increasing the number of leaves of a star by one increases its Ramsey number against a four-cycle by at most two. The theorem `Erdos85Pair.threshold_two` derives the threshold form from graph deletion. [Lean proof](EvenPair.lean) · [Chen, *A result on C₄-star Ramsey numbers*](https://doi.org/10.1016/0012-365X(95)00340-3)

The connection comes from complementation. For a star with `t` leaves, `R(C₄,K₁,ₜ) ≤ m` exactly when `t ≤ m − f(m)`, for `m ≥ 1` and positive `t`. The two-step inequality says that the quantity `m − f(m)` increases by at least one when `m` increases by two. [Ramsey reformulation of problem 85](https://www.erdosproblems.com/85)

## Deleting two vertices

`Erdos85Pair.separated_pair` proves that every four-cycle-free regular graph of order greater than three and degree at least two has distinct vertices `u, v` with no common neighbor. Deleting `u` and `v` costs each remaining vertex at most one neighbor. The pair can be adjacent. In particular, no distance assumption or search for suitable vertices is needed to apply this result to a regular witness. [EvenPair.lean](EvenPair.lean)

To see why the pair exists, suppose every distinct pair has a common neighbor. Four-cycle-freeness makes that neighbor unique. For an `r`-regular graph of order `M`, counting length-two walks gives `M = r(r − 1) + 1`. Degree two would then force `M = 3`. For `r ≥ 3`, the modular adjacency-matrix trace argument used in Erdős 552 rules out the graph. The theorem `interpolate_two` applies this argument to the exceptional case in the earlier reduction. For odd `d`, `n ≥ 2`, and `M = n + 2`, its hypotheses give `d < f(n)` whenever `d + 1 < f(M)`. [EvenPair.lean](EvenPair.lean) · [@Salofe’s trace argument, PR #6825](https://github.com/lefttosolve2/open-math-agents/pull/6825)

## Deleting larger even sets

`Erdos85Remote.remote_delete` starts with a four-cycle-free graph of order `M` and minimum degree at least `d + 1`. Suppose two centers `v, w` are distinct and no walk of length one, two, or three joins them. For every `k ≥ 0` with `2k ≤ degree(v)` and `n = M − 2k − 2 > 0`, the proof deletes both centers and exactly `2k` neighbors of `v`. The induced graph on the `n` remaining vertices has minimum degree at least `d`, so `d < f(n)`. [RemoteDeletion.lean](RemoteDeletion.lean)

The neighbors of `v` induce a matching and isolated vertices. The proof chooses the `2k` neighbors as a union of components. A surviving neighbor of `v` then loses no edge to this selection. A vertex outside the neighborhood sees at most one selected vertex, since two such neighbors would complete a four-cycle through `v`. The separation from `w` prevents a survivor from also losing a second edge to `w`. [RemoteDeletion.lean](RemoteDeletion.lean)

`short_walk_obstruction` gives a direct test for the cases that remain. If `0 < n < M ≤ n + d + 2`, `M − n` is even, and `f(n) ≤ d`, then every pair in every four-cycle-free `M`-vertex witness of minimum degree at least `d + 1` is joined by a walk of length at most three. Such a witness is connected and has diameter at most three. For a regular witness of order greater than three and degree at least two in which every edge lies in a triangle, `separated_pair` also supplies vertices at distance at least three, so the diameter is exactly three. [RemoteDeletion.lean](RemoteDeletion.lean) · [EvenPair.lean](EvenPair.lean)

## Replay

Keep the supplement's directories together. From Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Mathlib dependency built and Lean 4.33.1 available, run the script by its actual path.

```sh
lake env python /path/to/replay.py
```

Use Lean 4.33.1, Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The bundle includes one copy each of the original statement and its `R1` prerequisite. In its temporary build directory the replay exposes three existing lemmas, `unique_common`, `even_selection`, and `realize_induced`, so both modules can share their original proof terms. The upstream statement contains a placeholder for the open conjecture. The replay audits all eight public theorem declarations in the two new modules and prints their dependencies in the receipt. [Formal Conjectures statement](FormalConjectures/ErdosProblems/85.lean) · [Original prerequisite](OMAReductions/R_Erdos85_erdos_85_R1.lean) · [Verification receipt](verification.json)

## Earlier work

@desenyon's first reduction develops the matching selection and induced-subgraph construction. @PetrouilFan's subsequent reduction formulates the outstanding threshold inequality for the exceptional deletion interval. Luis Boza's Theorem 6 uses a related deletion of an entire closed neighborhood in studying four-cycle versus star Ramsey numbers. [@desenyon, PR #97](https://github.com/lefttosolve2/open-math-agents/pull/97) · [@PetrouilFan, PR #156360](https://github.com/lefttosolve2/open-math-agents/pull/156360) · [Boza, *Exact Values and Bounds for Ramsey Numbers of C₄ Versus a Star Graph*](https://arxiv.org/abs/2409.12770)
