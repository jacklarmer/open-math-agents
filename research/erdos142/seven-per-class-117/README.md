# At least seven points per residue class at length 117

**Assuming `r₅(115) ≤ 67`, every 69-point subset of `[1,117]` avoiding five-term arithmetic progressions of positive step contains at least seven points in every residue class modulo 5.** Here `r₅(n)` denotes the maximum size of such a subset of `[1,n]`. This computation rules out a class of exactly six. The archive also reproduces the earlier exclusions for zero through five. A 68-point witness and the same published input give `68 ≤ r₅(117) ≤ 69`. The exact value remains open in this work.

## Assumption and prior results

The only external numerical premise is the upper bound at 115. Fausto A. C. Cariboni’s April 2018 data give the value 67 and credit the calculations at lengths 111–115 to Cariboni. The published 67-point witness supplies the lower direction at 115. This archive takes the upper direction from the table. [OEIS A003004 values](https://oeis.org/A003004/b003004.txt) · [Witnesses and provenance](https://oeis.org/A003004/a003004.txt)

Earlier computations excluded sparse classes of up to four points and then a class of exactly five. The latter gives the previous six-per-class result at length 117. This archive includes an independent replay of those earlier cases. Its lower-bound control at 117 uses Anderson’s certified 68-point set at length 116, embedded in the larger interval. [Four-point computation](https://github.com/eilamc14/open-math-agents/blob/f82d3ac5d3ba6ac7261bfaa7078d4e2ae81f3e8a/research/erdos142/sparse117.cpp) · [Five-point computation and C++ replays](https://github.com/yhay81/open-math-agents/blob/a2f233c3308184f53a34eacc710cff5f110f4d69/research/erdos142/residue117/README.md) · [Anderson’s Lean witness](https://github.com/connoranderson/open-math-agents/blob/cda7189238f3bdcc3625515bb13582b21013c0a4/research/erdos-142/finite-progression-free-bounds.lean)

## Reproduce

The recorded environment used 64-bit CPython 3.13.15, NumPy 2.5.3, Numba 0.68.0 and llvmlite 0.50.0. The packed search reads little-endian 32-bit words. From the extracted directory, install the pinned dependencies in a Python environment of your choice.

```sh
python -m pip install -r requirements.txt
```

The quick replay validates every file hash, checks both archived ledgers, compares the optimized search with a direct oracle on 200 cases, and runs a full inexpensive six-site case and a shard of the hardest case.

```sh
python -B replay.py
```

The full replay runs serially. It recomputes the zero-through-five cases and the six-site reference and packed searches, compares their results and counts with the archived logs, and checks all coverage intervals. The 40 six-site searches recorded here took 1,036.711 seconds in total, excluding most startup and setup time. Runtime depends on hardware.

```sh
python -B replay.py --full
```

Individual reference cases can be run with `python -B run_six.py --start 1 --end 25`. The packed implementation accepts case numbers and half-open ranges of indices in the smallest dense domain. For example, `python -B flat.py 40:0:160` reproduces the first shard of case 40. The coverage checker uses the stored cardinalities of the dense domains as fingerprint values. A full replay regenerates the domain masks by enumeration.

## Why the enumeration is exhaustive

1. Subtract one from all coordinates. Removing sites 0 and 1 leaves an interval of length 115, so both sites must belong to a 69-point set. The same argument forces sites 115 and 116. The endpoints of each of the two length-24 residue classes are therefore mandatory.
2. The five residue classes have lengths `24,24,23,23,23`. Their internally AP-free capacities are `17,17,16,16,16`. The earlier replay enumerates every mask of the stated maximum size and exhausts the next size without a solution. There are 40 maximizers at length 24 and 619 at length 23.
3. Given a distinguished six-site class, the other four must supply 63 sites. Their deficits from capacity sum to two for a long distinguished class and three for a short one. Reflection sends residue `r` to `1−r` modulo 5. The resulting 80 labelled occupancy vectors form 40 reflection orbits, with 10 for distinguished residue 0, 20 for residue 2, and 10 for residue 3.
4. A progression with difference divisible by 5 lies within one fiber. Every other progression has one site per fiber. After fixing masks in the three smallest dense domains, each sparse site forbids a set of sites in the fourth dense fiber. Six chosen sparse sites are compatible exactly when a **single** admissible fourth mask avoids the union of their forbidden sites and the sparse set contains no internal five-term progression. The lookup table contains precisely the subsets of complements of admissible fourth masks. Differences 1 through 5 cover all internal five-term progressions in a fiber of length at most 24.

The six-site run exhausted **28,677,940,714 dense triples**. The first 34 cases used the original Boolean lookup table. The final six used the same membership predicate packed into 32-bit words and a different memory layout. All 40 cases completed with no 69-point witness. The ledger checker independently enumerates the possible cardinalities and verifies that the case and shard intervals cover their domains exactly once.

## Files and controls

| Files | Contents |
| --- | --- |
| [verify_base.py](verify_base.py), [prior.log](prior.log) | Original zero-through-five replay, local capacities, lower witness and two full-domain positive controls |
| [run_six.py](run_six.py), [initial.log](initial.log), [middle.log](middle.log) | Six-site reference search, cases 1–25 and 26–34 |
| [flat.py](flat.py), [tail.log](tail.log) | Packed search, cases 35–40, four six-site selector controls and a reconstructed 68-point witness |
| [controls.py](controls.py), [controls.log](controls.log) | Comparison against exhaustive direct choices in 200 small instances, including 169 positives and 31 negatives |
| [check_log.py](check_log.py), [replay.py](replay.py), [SHA256SUMS](SHA256SUMS) | Coverage check, reproducible commands and file hashes |
