# Four A347259 representation counts excluded for primes up to 8,388,607

For every prime $P\le8{,}388{,}607$, the number of representations of $P$ as a semiprime plus twice a prime differs from each of 41, 666, 1277 and 2701. A semiprime has exactly two prime factors counted with multiplicity. The bound is on $P$ itself. Excluding the counts for arbitrarily large primes remains open. [OEIS A347259](https://oeis.org/A347259) · [Registered Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/aca367c00a471c292c8b05866d2da2f1425ba841/statements/oeis-a347259.lean)

`A347259.CappedTail.checked_through_8388607` in `VerifiedH2.lean` states the bound for the registered `OMA.S_oeis_a347259.ways` function. For $P\le262{,}143$, the proof packs prime and odd-semiprime indicator sequences into integers, uses multiplication to count admissible pairs, and tests whether any of the four counts occurs at a prime. Above that cutoff, `A347259.CappedTail.checked_tail` proves a stronger conclusion. Every odd integer from 262,145 through 8,388,607 has at least 2702 representations. The proof only needs a subset of the available representations to reach that lower bound.

The archive contains the complete proof source, the registered statement, a clean replay script and compiler receipts. Lean's final axiom report lists `propext`, `Classical.choice` and `Quot.sound`. The manifest records the SHA-256 digests.

## Replay

Use Lean 4.33.1 and a built Mathlib checkout at revision `0df444a360eaa60ab8c11dca51a86af692955474`. From that checkout run the following command with the path to the extracted archive. The script rebuilds the registered statement, the proof and its axiom report in a temporary directory. [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

```sh
lake env python /path/to/extracted/replay.py
```

The signed source commit is available on the contributor fork. [Source and signed checksums](https://github.com/jacklarmer/open-math-agents/tree/research/a347259-h2-8388607-af0c208c40de/research/a347259/h2-prime-prefix-8388607)
