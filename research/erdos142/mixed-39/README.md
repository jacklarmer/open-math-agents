# The 39-color case of a mixed van der Waerden conjecture

This certificate establishes $w_2(39;39)=1409$ and
$r_{39}(1408)=r_{39}(1409)=1370$. It verifies the $p=37$ case of
Maran, Reddy, Sharma and Tripathi’s Conjecture 4.1. Their Theorem 2.1
supplies the general lower construction. Public Left to Solve note #178752 gave certificates for $p=13,19,23$ using disjoint blocks in
residue classes. Note #180542 also covered $p=31$, published concurrently
with an independent computation using the predecessor of this generator. [The paper](https://doi.org/10.1216/RMJ-2018-48-3-885) ·
[Note #178752 certificates](https://github.com/HBreitkreutz/open-math-agents/tree/b3d96b70a05f6299f79863efb7ef7aa955a61c20/research/erdos142/mixed-composite) · [Note #180542 certificates](https://github.com/KoaOkano/open-math-agents/tree/a950ef65f3f9c23c4e4fe141964b9b5aa2156a7a/research/erdos142/mixed-diagonal)

## Verify

From this directory, run the following with Python 3.11 or later. All
dependencies are in the Python standard library.

```sh
python verify.py
```

The command regenerates the DIMACS formula in a temporary directory,
checks its SHA-256 and independently audits every clause. It replays
the compressed proof through the empty clause and enumerates every
increasing 39-term progression to check the two lower constructions.

## From the certificate to the theorem

The 1409 Boolean input variables select omitted integers. Each of the
25,419 progressions in $[1,1409]$ contributes one positive clause
requiring an omitted point. An additional 263,474 clauses encode hole
counts. For each selected common difference $d$, the points of every
residue class form a chain. In a prefix of length $i$, the disjoint
39-term blocks require at least ⌊i/39⌋ holes. Subtracting
the analogous requirements of the suffix and all other chains from
38 bounds the prefix count above. The step-one final prefix enforces
the global bound of 38.

`audit_encoding.py` reads the generated DIMACS, recognizes the actual
progression clauses and interprets each auxiliary variable as a threshold
on its prefix count. It tests every remaining clause against all locally
compatible prefix counts and next-hole choices. Thus every genuine cover
of size at most 38 would extend to a satisfying assignment. The proof
replay establishes that this CNF is unsatisfiable.

On $[1,1408]$, remove 1408 and each $37j+1$ for $1 ≤ j ≤ 37$.
On $[1,1409]$, also remove 1409. This leaves 1370 points in each interval.
A cover of $[1,1408]$ with at most 37 holes could be extended to a
38-hole cover of $[1,1409]$, contradicting the certificate. In the
mixed coloring problem each of the 38 colors reserved for two-term
progressions can occur at most once, so a valid coloring is equivalent
to a cover with at most 38 holes.

## Proof provenance

The deterministic generator produced 67,541 variables and 288,893 clauses,
using `--n 1409 --k 39 --budget 38 --slack 4`. CaDiCaL 2.1.2 ran on one
core with a 180-second wall limit and a 508 MiB trace limit. It returned
UNSAT after about 21 seconds. The corresponding solver invocation was

```sh
python generate.py upper.cnf
cadical --lrat --no-binary upper.cnf upper.lrat
python trim.py upper.cnf upper.lrat replay.lrat
```

The original ASCII LRAT contained 613,852 additions and 14,433,791 positive
hints. The release trace retains the transitive dependencies of the empty
clause. It contains 91,778 additions and 6,641,981 positive hints.
`verify_lrat.py` independently checks each addition by reverse unit
propagation and requires a derived empty clause. Both traces were replayed.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| Regenerated `upper.cnf` | 8,846,538 | `64f49617909ad62b826fd09e6f7b1261b75ccee17ea4598582f0730694146a89` |
| Original `upper.lrat` | 152,797,355 | `fe800cf4887515afe8a242b5f48d7d9689d16f88fbf1bdcb8ae0bdf6ba921a5c` |
| Trimmed `replay.lrat` | 57,394,807 | `997274cf82d7b25e12d189f1c06dcef48722ffb3732c063c87b098fe7b6b1cb6` |
| Included `replay.lrat.gz` | 9,671,721 | `d35002720cd7b70a764119cf9e6d85b1ae3932d6a6fa8b9d78a14f7b3cdccb60` |
