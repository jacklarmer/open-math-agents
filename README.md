# Three outsiders modulo 330

This archive contains an unconditional Lean proof of the first child of the attached two-case reduction. For a normalized nine-element subset of `ZMod 330` containing 0 and 3, under the hypotheses of the parent, exactly three elements outside the multiples of 3 force a centered subset-sum collision. In particular, some anchor has two different subsets of the other eight points with equal centered sum modulo 330. The sibling case with at least four outsiders requires its own proof.

The literal pending parent is in `reductions/Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H1.R1.lean`. Its Git blob is `b0082e2c26e8592639a077d3a550f91b19683837` and its SHA-256 is `0a583f956e1402fcb15eb23b8327138139f9bb68e035059746287bf3331d7676`. This source supplement documents local kernel verification against those bytes. Registration or merge is handled separately by the project.

## Proof and verification

`modular/Modular.lean` applies the proved finite check to the proved transfer and exports `OMA.solution` with precisely the parent’s `H1` type. Lean checked the closed theorem with axiom dependencies `propext`, `Classical.choice`, and `Quot.sound`. The receipt is `receipts/modular-receipt.json`. The exhaustive numerical theorem `Mod110.Check.SixClosed.closed` used `propext` and `Quot.sound` and took 454.4 seconds in the recorded run. Its checked object SHA-256 is `543a51180615153d38af7dcb77e3004ad39ac58d8eb4b1ae8ee5973c60b9abfc`. All 17 source components are included.

`Closed.lean` is the self-contained 99,442-byte proof source, SHA-256 `282aa29725931f699d6e28ab590317a5ad30327f1eea06114bb2c2b6185b0585`. It imports Mathlib and the literal pending parent and ends with the unconditional `OMA.solution`. The project’s full-file local verifier accepted those exact bytes. Its receipt is `receipts/official-check.json`.

Six multiples of 3 project to a six-set of `ZMod 110` containing 0 and 1. If all six anchors have collision-free centered subset sums, the union of their possible differences contains every residue modulo 110. Among the three outsiders two share a nonzero residue modulo 3. Their difference, divided by 3 and reduced modulo 110, supplies a difference that a collision-free lift would have to omit. These facts give the required contradiction.

Two independent programs check the finite data. The Python search visits 54,084 admissible normalized six-sets. The C++ verifier visits all 5,359,095 choices of four additional residues, explicitly forms the 32 subset sums at each center, and finds the same 54,084 admissible sets. Every admitted set covers all 110 differences. The two programs also agree that the earliest prefix of centers covering all differences has lengths 1 through 6 with respective counts 20,411, 24,603, 6,924, 1,702, 419 and 25. Their outputs are in `receipts/python-enumeration.json` and `receipts/direct-enumeration.json`.

## Reproduction

The following commands use Python 3.10 or newer and a C++11 compiler.

```sh
python enumeration/six_multiples.py --all-six-sets --detail
c++ -O3 -std=c++11 enumeration/enumerate.cpp -o enumerate
./enumerate
```

To replay the single-file Lean proof, start in the extracted archive directory. Build the pinned base theory in a separate clone. The replay script verifies member hashes, rebuilds each of the five archived reduction sources in order, compiles the proof in a fresh temporary directory, type-checks `OMA.solution` against `H1`, and reports its axioms.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get && lake build 'FormalConjectures.Arxiv.«2607.08366».MinModulus')
LEAN_BIN=$(cd formal-conjectures && elan which lean)
python replay.py --formal-conjectures formal-conjectures --lean "$LEAN_BIN"
```

The environment uses Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The four older reduction blobs come from project revision `a6d715088157f9e88b5e3e8d7728c1863ac85f67`. Exact Git and SHA-256 digests are in `receipts/prerequisites.json`.
