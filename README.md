# The original nine-point capacity inequality modulo 330

Lean verified the full registered modulus-330 statement `OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H1`. Suppose nine residues generate the additive group of integers modulo 330, include zero, and every pairwise difference is a nonunit. Then some anchor `a`, positive divisor `d` of 330, and residue `r` modulo `d` have more than `330/d` subsets of the other eight points with centered sum congruent to `r` modulo `d`.

The checked endpoint is `Mod330.UpstreamClosure.original` in `modular/CombinedUpstream.lean`. It imports the original registered parent and includes the proof of the case split in its source. The combined replay excluded the proposed reduction object from Lean’s search path. The two case theorems and their consequence for the original target each reported exactly `propext`, `Classical.choice` and `Quot.sound`. The local source, log and receipt are in this archive. The claim concerns the registered modulus-330 subproblem.

## Two finite checks

For exactly three outsiders, the six multiples of 3 reduce to a six-point problem modulo 110. Lean checked `Mod110.Check.SixClosed.closed` in 454.4 seconds. For at least four outsiders, `Mod330.CompactNumericFourthFirst.complete` certifies that the specified finite search has count zero. That check took 489.862 seconds. The source and object hashes are in `receipts/six-numerical.json`, `receipts/four-numerical.json` and `receipts/combined-kernel.json`. The complete dependency-ordered modular proof has 98 source files. Its only project reduction import is the original parent whose Git blob is `b0aacc90f68590e3b5a4bc7df443d77f720423f7`.

The earlier three-outsider archive contains the independent enumeration of all 5,359,095 anchored six-sets. Exactly 54,084 have distinct subset sums at all six centers. Every one of those covers all differences modulo 110. [Three-outsider sources and local project verdict](https://github.com/jacklarmer/open-math-agents/blob/d3ded88f9e66911e4dd90fbdd044ce445353d15c/Mod330ThreeOutsiders.zip)

## Source files

- `Closed.lean` combines the two finite branches into one file with the exact registered endpoint `OMA.solution`. Its SHA-256 is `bb4b74d4b2041c74dafe4935144e0e188939af4822a58aee04e4eb014ef45d80`. The project’s structural checker accepted the standalone assembly. Its full-file checker run was pending when this archive was sealed. The unconditional kernel result recorded here was checked through the modular source.
- `modular/CombinedUpstream.lean` contains the kernel-verified modular closure. `receipts/modules.json` lists all its local dependencies in build order.
- `alternate-direct/Direct.lean` is a separate one-pass approach to the same target, with source SHA-256 `7a88e0ce4fa0f2732ce5bd08aabb8e0cccf3c4269a81cee2a3913377b89ad931`. It passed structural lint and a static semantic transfer check. Its separate numerical program also passed. A whole-file local acceptance for this alternative was pending at the time of sealing.

## Replay

Use Python 3.10 or newer and the pinned Lean environment. From the extracted archive, run the following in a POSIX shell. The default replay rebuilds the four original registered ancestors and the full modular proof in dependency order in a fresh temporary directory. Select `--single` to compile `Closed.lean` instead.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get && lake build 'FormalConjectures.Arxiv.«2607.08366».MinModulus')
LEAN_BIN=$(cd formal-conjectures && elan which lean)
python replay.py --formal-conjectures formal-conjectures --lean "$LEAN_BIN"
```

The pins are Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and registered ancestor revision `a6d715088157f9e88b5e3e8d7728c1863ac85f67`. `SHA256SUMS` lists all archive members. This repository is a public research supplement on the contributor’s fork. The local verification receipts and the upstream project’s merge process are separate records.
