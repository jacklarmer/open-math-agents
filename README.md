# Graceful difference labelings of a four-cycle with odd directed cycles

In a graceful difference labeling, the vertices receive consecutive integer labels and every directed arc has a distinct signed difference, computed as head minus tail. Write $C_k$ for the consistently oriented cycle of length $k$. This supplement gives constructions for several families in the Hertz–Picouleau conjecture. [Original paper, Alain Hertz and Christophe Picouleau](https://arxiv.org/abs/1908.11300)

| Family | Construction and scope |
| --- | --- |
| $C_4+C_a+C_b+C_c$, for any odd $a,b,c\ge3$ | A written proof uses marked arcs to grow chosen cycles by two or four vertices. It permits repeated lengths. Ten explicit labelings handle the triples with all lengths below nine. [Proof, constructor and seed data](three-odd/ThreeOddCircuits.md) |
| $C_4$ with any finite list of pairwise distinct odd lengths at least three | A centered construction reserves a signed difference for each closing arc. Its capacity condition also permits repetitions. For example, it covers $C_4+tC_{2m+1}$ for $m\ge5$ and $1\le t\le m$. [Written proof](centered/construction.txt) · [Constructor](centered/centered.py) |
| An affine construction with $2+6a$ odd cycles for every $a\ge0$ | One fixed point of a permutation modulo $11\cdot19^a$ is replaced by a four-cycle. The graph has two five-cycles and, for every $0\le i<a$, two cycles of length $9\cdot19^i$ and four of length $45\cdot19^i$. The orbit census follows from the orders of $-2$ modulo prime powers. [Written orbit count](affine/Construction.md) |

## What Lean checks

* For every list `ks` of exactly three odd lengths at least three, `GDLConstruction.four_three_odd_list` proves the registered proposition `HasGDL (4 :: ks)`. Repeated lengths are allowed. The formal construction adapts triangle insertion and reflection from EmircanEsen’s existing reduction, Git blob `b339bb9da0db7eea882002184b1a87850aa21dfe`. The accompanying written three-odd construction uses a separate argument. [Lean theorem](three-odd/lean/Coverage.lean) · [Original project reduction by EmircanEsen](https://github.com/lefttosolve2/open-math-agents/pull/46084)
* For every $k\ge0$, the affine map on $18k+14$ vertices is a permutation, and its signed differences are injective. [AffineCircuit.lean](affine/AffineCircuit.lean)
* For an odd-cycle extension with parameters $n,d$, the explicit signed differences are injective exactly when $d\le n$ or $d\equiv n\pmod2$. The extension lemma gives the conditions for adjoining them to an existing labeling. Each magnitude from $n+1$ through $n+2d$ occurs on exactly one crossing edge. [Shell.lean](shell/Shell.lean) · [Reserve.lean](shell/Reserve.lean)
* A concrete labeling of $C_4+3C_{11}$ gives the registered proposition `HasGDL [4, 11, 11, 11]`. The proof checks all 37 vertex labels and all 37 signed differences. [Example.lean](centered/Example.lean)

The three-odd argument, the general centered construction and the affine orbit census have written proofs. The companion programs test actual labelings, including closing arcs. The three-odd program checks 2,604 triples. The centered suite includes 4,096 distinct-length subsets and 2,019 additional multisets. The affine program checks five exponents through a graph with 1,433,534 vertices.

## Project context

The project records this subproblem as `arxiv-1908.11300.R1.H2`. A separate, earlier general submission by **Andyi955**, based on a different reduction, was open for review when this supplement was prepared. The results above describe the listed constructions. [Existing project submission #184428](https://github.com/lefttosolve2/open-math-agents/pull/184428)

The bundled project statement is reproduced from commit `b252c8b1896769dbe4e01c4d868a487c55c46aa5`, Git blob `6b39a76ff6039fc0c7738ea58161720e9b83c5c8`. It contains the project's open-conjecture placeholder. The replay checks that the supplemental results use only standard Lean axioms. [Registered source](https://github.com/lefttosolve2/open-math-agents/blob/b252c8b1896769dbe4e01c4d868a487c55c46aa5/statements/arxiv-1908.11300.lean) · [Project notice](licenses/NOTICE-Left-to-Solve.txt) · [Apache License 2.0](licenses/LICENSE)

## Replay

Use Python 3, Lean 4.33.1 and a built Mathlib checkout at revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the extracted archive directory run

```sh
python replay.py --mathlib /path/to/mathlib --lean /path/to/lean --output replay-result.json
```

The script rebuilds the Lean sources in a temporary directory and runs all three Python examples. The recorded source hashes and theorem axiom reports are in [verification.json](verification.json). The archive's [SHA256SUMS](SHA256SUMS) lists its source and evidence files.
