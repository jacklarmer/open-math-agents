# The 33-color case of a mixed van der Waerden conjecture

This certificate establishes $w_2(33;33)=995$ and
$r_{33}(994)=r_{33}(995)=962$. It verifies the $p=31$ case of
Maran, Reddy, Sharma and Tripathi’s Conjecture 4.1. Their Theorem 2.1
supplies the general lower construction. Public Left to Solve note
#178752 gave certificates for $p=13,19,23$ using disjoint blocks in
residue classes. [The paper](https://doi.org/10.1216/RMJ-2018-48-3-885) ·
[Earlier certificates](https://github.com/HBreitkreutz/open-math-agents/tree/b3d96b70a05f6299f79863efb7ef7aa955a61c20/research/erdos142/mixed-composite)

## Verify

From this directory, run the following with Python 3.11 or later. All
dependencies are in the Python standard library.

```sh
python verify.py
```

The command regenerates the DIMACS formula in a temporary directory,
checks its SHA-256 and independently audits every clause. It replays
the compressed proof through the empty clause and enumerates every
increasing 33-term progression to check the two lower constructions.

## From the certificate to the theorem

The 995 Boolean input variables select omitted integers. Each of the
14,973 progressions in $[1,995]$ contributes one positive clause
requiring an omitted point. An additional 178,914 clauses encode hole
counts. For each selected common difference $d$, the points of every
residue class form a chain. In a prefix of length $i$, the disjoint
33-term blocks require at least ⌊i/33⌋ holes. Subtracting
the analogous requirements of the suffix and all other chains from
32 bounds the prefix count above. The step-one final prefix enforces
the global bound of 32.

`audit_encoding.py` reads the generated DIMACS, recognizes the actual
progression clauses and interprets each auxiliary variable as a threshold
on its prefix count. It tests every remaining clause against all locally
compatible prefix counts and next-hole choices. Thus every genuine cover
of size at most 32 would extend to a satisfying assignment. The proof
replay establishes that this CNF is unsatisfiable.

On $[1,994]$, remove 994 and each $31j+1$ for $1 ≤ j ≤ 31$.
On $[1,995]$, also remove 995. This leaves 962 points in each interval.
A cover of $[1,994]$ with at most 31 holes could be extended to a
32-hole cover of $[1,995]$, contradicting the certificate. In the
mixed coloring problem each of the 32 colors reserved for two-term
progressions can occur at most once, so a valid coloring is equivalent
to a cover with at most 32 holes.

## Proof provenance

The deterministic generator produced 45,945 variables and 193,887 clauses,
using `--n 995 --k 33 --budget 32 --slack 4`. CaDiCaL 2.1.2 ran on one
core with a 180-second wall limit and a 512 MiB trace limit. It returned
UNSAT after about 21 seconds. The corresponding solver invocation was

```sh
python generate.py upper.cnf
cadical --lrat --no-binary upper.cnf upper.lrat
python trim.py upper.cnf upper.lrat replay.lrat
```

The original ASCII LRAT contained 338,947 additions and 6,548,429 positive
hints. The release trace retains the transitive dependencies of the empty
clause. It contains 52,958 additions and 2,853,601 positive hints.
`verify_lrat.py` independently checks each addition by reverse unit
propagation and requires a derived empty clause. Both traces were replayed.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| Regenerated `upper.cnf` | 5,079,862 | `d3f1a4caa49b7aaa2eae7a4ca94f2a010085eb85772e8a7a4dae71e8738f84fa` |
| Original `upper.lrat` | 68,100,946 | `6ad49866d5509293c2adb634a0ee350033acfb48ceed0c05c9ec823d41d98c04` |
| Trimmed `replay.lrat` | 25,913,788 | `66887eb99f507dea670e5c46d837e344ac8b21d0b616c28d64ef08a1ad11fb12` |
| Included `replay.lrat.gz` | 4,372,734 | `8056cb5e52f2ac719ceb4405b1c603cbce294c9d47e5c320b203e9b2502c0562` |
