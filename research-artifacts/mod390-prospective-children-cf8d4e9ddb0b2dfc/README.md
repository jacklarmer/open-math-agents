# Four proposed cases for the modulo-390 capacity bound

The project checker accepted three of the four single-file child proofs when run locally against the four-child reduction proposed in [pull request 246189](https://github.com/lefttosolve2/open-math-agents/pull/246189). The fourth file reached the checker's 30-minute compilation limit. These results concern the exact bytes in this archive and the proposed reduction. Each accepted file produced the guarded `OMA.solution` with axioms `propext`, `Classical.choice` and `Quot.sound`.

| Child | Hypothesis distinguishing the case | Local outcome | Memory limit | Wall time |
| --- | --- | --- | --- | --- |
| H1 | At most two residues outside the zero class modulo three | Accepted | 13 GiB | 926.1 s |
| H2 | Contains 0 and 3 with exactly three outside residues | Accepted | 13 GiB | 1,024.1 s |
| H3 | Contains 0 and 3 with at least four outside residues | Compilation timed out | 13 GiB | 1,806.7 s |
| H4 | One of six specified triples with nonunit differences modulo 130 | Accepted | 6 GiB | 683.0 s |

H1 and H2 had first reached the 6 GiB memory limit. H3 also reached that limit on its initial attempt. A separate [modular proof of the four-outsider case](https://github.com/jacklarmer/open-math-agents/blob/c77cf65244e98b61cdd01e573586e8a75a7b2702/research-artifacts/mod390-capacity-proof-56ebc845ca7017ec/README.md) is available.

## Reproduction

Use upstream project revision `10ef10427671de54c810f3c0426e9d072ee1e731` and Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. After setting up the project checker, copy the provided `reductions/` and `proofs/` files into the corresponding checkout paths. For each child, run `bash tools/check.sh <proof-path> <verdict-json-path>` from the repository root with the corresponding memory budget. `SHA256SUMS` covers all sources and the per-child checker receipts, including the H3 timeout. Timings are wall time on the contributor's machine.
