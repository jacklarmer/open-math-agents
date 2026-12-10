# Strict prime-gap records for OEIS A220095

OEIS A220095 lists positive integers `k` for which the open interval `(k − √k, k)` contains no prime. The seven listed values are **1, 2, 11, 29, 125, 126, and 127**. The assertion that there are no further values is equivalent to a single integer inequality checked only at strict record gaps with lower prime endpoint at least 127. [OEIS A220095](https://oeis.org/A220095) · [Lean proof](PrimeEndpoints.lean)

## The exact criterion

Take consecutive primes `p < q` and write `d = q − p`. For `p < k ≤ q`, the largest prime strictly below `k` is `p`. Writing `t = k − p`, the interval contains a prime exactly when `t² < k`, or equivalently `t(t − 1) < p`. Equality `t² = k` puts `p` on the excluded left endpoint and therefore fails the test. Since `t(t − 1)` increases for positive integers `t`, the hardest case in the gap is `k = q`, including when `q` itself is prime. Its test is `d(d − 1) < p`. Thus a failure at an upper prime would satisfy `d(d − 1) ≥ p`. [Theorems `gap_iff`, `of_endpoint`, and `tail_iff`](PrimeEndpoints.lean)

A **strict record in the tail** is a gap `q − p` longer than every consecutive-prime gap `s − r` with `127 ≤ r < p`. The gap beginning at 127 qualifies automatically. A tie for an earlier record adds no test, because the right-hand side `p` has increased. More generally, if an earlier gap is at least as long, its inequality implies the inequality for the later gap. Consequently **all positive exceptions belong to the seven listed values if and only if `d(d − 1) < p` for every strict record in this tail**. The proof uses induction on `p`. Visser previously used maximal prime gaps to propagate a related strong Andrica bound. [Theorem `catalog_iff_records`](PrimeEndpoints.lean) · [Matt Visser, *Strong version of Andrica's conjecture*](https://arxiv.org/abs/1812.02762)

## Finite checks and the unbounded question

@RicoMinovo's project reduction proves that all seven listed values really lack a prime in the open interval. @lennyRug's sibling submission invokes that finite theorem. In this supplement, `finite_cases` checks the complementary finite assertion by finding a prime witness for each other positive `k ≤ 127`. Together these cover the initial range exactly. [Reduction, PR #160611](https://github.com/lefttosolve2/open-math-agents/pull/160611) · [Sibling proof, PR #239043](https://github.com/lefttosolve2/open-math-agents/pull/239043) · [Lean finite check](PrimeEndpoints.lean)

Visser's published verification gives `√q − √p < 1/2` for successive primes whose lower endpoint satisfies `p < 2⁶⁴`, apart from six exceptions all below 127. `bounded_of_andrica` proves in Lean that an external bound of this form for `127 ≤ p < B` implies that every integer `127 < k ≤ B` has a prime in the desired interval. The endpoint `k = B` is covered because its preceding prime satisfies `p < k`; the following prime may lie above `B`. Applying the paper with `B = 2⁶⁴` therefore excludes every `k` in **`127 < k ≤ 2⁶⁴`**. The replay checks the implication, with Visser's large finite prime-gap verification supplied by the paper. The question of additional exceptions beyond that range remains open. [Lean transfer theorem](PrimeEndpoints.lean) · [Published verification](https://arxiv.org/abs/1812.02762)

## Replay

Keep `replay.py` beside `PrimeEndpoints.lean`. From a checkout using Lean 4.33.1 and built Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, run the script by its actual path.

```sh
lake env python /path/to/replay.py
```

The replay audits the axioms of all 13 Lean theorems and independently checks every positive integer through 200,000 with a prime sieve. It verifies that the first strict record in the chosen tail is the gap from 127 to 131 and that the seven listed values are exactly the failures in this finite run. Add `--receipt receipt.json` to retain the theorem audits, source hash, and finite-check results. [Replay script](replay.py)
