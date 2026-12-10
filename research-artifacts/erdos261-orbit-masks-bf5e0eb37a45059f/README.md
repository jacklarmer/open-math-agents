# Finite skip patterns for Erdős 261(ii)

The two Lean files certify an infinite family of odd starting values for the greedy orbit associated with the Erdős–Graham equation. Every start in this family reaches a state `(k, k)` after a positive even number of steps and lies outside three earlier families of certificates. The universal question in Erdős 261(ii) remains open.

## The certified family

Start the orbit at `(n + 1, 2n)`. At `(k, r)`, a take advances to `(k + 1, 2(r − k))` when `k + 1 < r`. Otherwise a skip advances to `(k + 1, 2r)`. Consider `q` initial takes followed by a skip, a take, and a skip. Put `v = n + 1 + q` and `G = 4 · 2^q`. The balance `8G = 11v + 9` certifies a hit at step `q + 3` for `v > 9`.

Begin with `(q, v) = (11, 5957)` and iterate `(q, v) ↦ (q + 10, 1024v + 837)`. The starts `n = v − q − 1` increase strictly. Their residues alternate between 1 and 3 modulo 4, so each residue class contributes infinitely many starts. `OrbitSTS.infinitely_many_new_starts` also verifies that every member lies outside the earlier zero-skip, one-skip, and skip–take–take–skip–take–take certificates. [MaskFamilies.lean](MaskFamilies.lean)

| Start `n` | `n mod 4` | Initial takes `q` | Steps to the certified hit | Diagonal state |
| ---: | ---: | ---: | ---: | ---: |
| 5,945 | 1 | 11 | 14 | (5,960, 5,960) |
| 6,100,783 | 3 | 21 | 24 | (6,100,808, 6,100,808) |
| 6,247,225,125 | 1 | 31 | 34 | (6,247,225,160, 6,247,225,160) |

## Reusing the certificates

`Erdos261OrbitBalance.hit_iff` characterizes a hit after any `t` steps by an equality of integers. For each skipped index `i` with `0 ≤ i < t` along the actual trajectory, add `2^(t−i)` to `A` and `i · 2^(t−i)` to `B`. The orbit hits at time `t` exactly when `4 · 2^t = (1 + A)(n + 1) + B + t + 2`. [OrbitBalance.lean](OrbitBalance.lean)

`OrbitMask.hit_start` checks a proposed word `w` of length `L` after `q` initial takes. In Lean, `true` denotes a skip and `false` a take. At level `v`, `gapWeight w v` equals the terminal gap `v + L + 2` plus `2^(L−i) · (v+i)` for each prescribed skip at position `i`, counted from zero. The theorem guarantees a hit after `q + L` steps when both conditions hold. [MaskFamilies.lean](MaskFamilies.lean)

```
2^(L + 1) < v + L
2^L · (4 · 2^q) = gapWeight w v
```

For a word starting directly at `(k, r)` with `r + g = 2k + 2`, `OrbitMask.hit_of_gap` uses the size condition `2^L < k + L` and the balance `2^L · g = gapWeight w k`. [MaskFamilies.lean](MaskFamilies.lean)

## Replay

The replay uses Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. It builds both modules in a fresh directory, audits the axioms of all 22 public theorems, and checks the three example orbits by direct integer iteration. Keep `replay.py` and the two Lean sources together and run this command from the pinned Mathlib or Formal Conjectures checkout with its dependencies built. [Recorded results](verification.json)

```sh
lake env python /path/to/replay.py
```

## Earlier work

@JamesSlash introduced the canonical residual orbit for part (ii). @TheBeems developed its gap and initial take-run estimate, the zero- and one-skip cases, and the subsequent two-skip certificate used in the comparison above. [Canonical orbit, PR #3193](https://github.com/lefttosolve2/open-math-agents/pull/3193) · [Gap and first two families, PR #230757](https://github.com/lefttosolve2/open-math-agents/pull/230757) · [Earlier two-skip family, PR #231782](https://github.com/lefttosolve2/open-math-agents/pull/231782)

Szabolcs Tengely, Maciej Ulas, and Jakub Zygadło used a greedy algorithm to verify that every positive `n ≤ 10⁴` has a representation of `n/2ⁿ` with increasing exponents beginning at `n + 1`. The first start in the table lies in their computational range. The two larger examples and the unbounded family extend beyond it. [On a Diophantine equation of Erdős and Graham](https://arxiv.org/abs/2008.01501)
