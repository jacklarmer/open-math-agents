# Seven points per residue class at length 117

**Every 69-point subset of `[1,117]` that avoids five-term arithmetic progressions of positive step contains at least seven points in every residue class modulo 5.** This unconditional finite result follows from an exhaustive search with every endpoint optional. All 69 cases completed with no counterexample, covering 51,326,139,063 dense triples. Two algorithms independently enumerated the fiber capacities. The times recorded for completed shards total 2,796.246 seconds on one thread.

The earlier six-per-class result used the tabulated value `r₅(115)=67` to fix endpoints. A separately published 68-point witness at length 116 serves here as a positive test at length 117. For context, that witness and the published value at 115 give `68 ≤ r₅(117) ≤ 69`. [Prior residue computation at length 117](https://github.com/yhay81/open-math-agents/blob/a2f233c3308184f53a34eacc710cff5f110f4d69/research/erdos142/residue117/README.md) · [Published table](https://oeis.org/A003004/b003004.txt) · [Anderson’s 68-point Lean witness](https://github.com/connoranderson/open-math-agents/blob/cda7189238f3bdcc3625515bb13582b21013c0a4/research/erdos-142/finite-progression-free-bounds.lean)

The preceding seven-per-class ledger imposed four endpoints and searched 40 six-site cases. Project desk note 189119 independently reproduced that conditional result. This replay checks all 69 cases of sizes three through six with every endpoint optional, including positive controls for all four endpoint patterns in a long fiber. [Conditional seven-per-class archive](https://github.com/jacklarmer/open-math-agents/tree/69c865da18c1351f9b56e4bf30023bc7a06a0f2b/research/erdos142/seven-per-class-117) · [Independent conditional computation](https://github.com/witeg4/open-math-agents/tree/207e05d2e4bdea2c628e5037fd204ef77f552279/research/erdos142-fibers)

## Reproduction

Use 64-bit CPython with the pinned dependencies, preferably in a virtual environment. The recorded machine used CPython 3.13.15 and a little-endian processor. Install from the extracted directory.

```sh
python -m pip install -r requirements.txt
```

The quick replay validates every payload hash, checks the complete archived ledger with a separate implementation, exercises all controls, and reruns one complete case and a shard of the largest case.

```sh
python -B replay.py
```

For a complete serial computation and comparison of every deterministic result with the archive, run the following command. The `--list` option on `verify.py` displays all cases and their domain sizes. A half-open range such as `69:0:1` selects the first mask in case 69’s smallest dense domain.

```sh
python -B replay.py --full
```

## Finite reduction

Number the sites from 0 through 116 by subtracting one. The five residue classes have lengths `24,24,23,23,23`. First enumerate masks of each required cardinality within a single residue class. A mask is admissible if it contains no five-term progression.

| Fiber length | Maximum size | At maximum | One below | Two below | Three below |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 23 | 16 | 619 | 10,157 | 66,206 | 230,225 |
| 24 | 17 | 40 | 4,011 | 45,242 | 221,226 |

The search checks every fixed-weight bitmask at the shown sizes and at the first impossible size. The ledger checker independently counts all large admissible masks by adding positions successively and testing each progression when its last point is added.

If one class has size at most six, the capacities above force it to be unique and to contain at least three sites. Reflecting `x ↦ 116−x` permutes the classes by `r ↦ 1−r` modulo 5. The four remaining classes must supply `69−t` sites for a distinguished class of size `t`. This gives the following exhaustive counts.

| Distinguished size | Labelled occupancy vectors | Reflection classes | Dense triples |
| ---: | ---: | ---: | ---: |
| 3 | 3 | 2 | 1,980,800 |
| 4 | 14 | 7 | 64,276,960 |
| 5 | 38 | 20 | 4,034,200,601 |
| 6 | 80 | 40 | 47,225,680,702 |
| **Total** | **135** | **69** | **51,326,139,063** |

A dense triple fixes one mask in each of the three smallest dense domains. Of the 1,653 progressions in the full interval, 1,368 have difference coprime to 5 and therefore visit every class. Once the three masks and a distinguished site are chosen, each such progression forbids a particular occupied site in the fourth dense class if its other four sites are occupied. The union of these forbidden sites over the selected distinguished sites must be disjoint from a **single** admissible fourth mask. The program tests this exactly using the downward closure of the complements of all fourth masks. The selected distinguished sites also have to pass their internal five-term progression test.

## Verification records

The log records the complete case descriptor and half-open work interval, nominal dense triples, and number of triples reaching the final joint-compatibility check. The ledger checker independently computes the occupancy vectors and fiber counts, and verifies closure of every interval with no gaps or overlaps. [Search](verify.py) · [Complete ledger](full.log) · [Independent ledger checker](check_logs.py) · [Execution receipt](run.json) · [SHA-256 manifest](SHA256SUMS)

The original worker stopped during case 68 after acknowledging 39,710,515,701 triples. Its last entry opened the index range `[516,559)`. The recovery worker recomputed that full range and continued through case 69. The merged ledger counts 11,615,623,362 triples from the recovery. The quick replay reconstructs the merged ledger byte for byte from the two raw attempts. Each completed interval contributes once. The two raw receipts retain the source hash and execution times. [Initial transcript](partial.log) · [Initial receipt](initial.json) · [Continuation transcript](resume.log) · [Continuation receipt](resume.json)

The controls exercise all four endpoint patterns in a long class and test internal progressions at the sparse threshold. They reconstruct 68-point examples in the two reflected orientations and compare the optimized search against direct enumeration on small instances. [Controls](controls.py) · [Control transcript](controls.log)
