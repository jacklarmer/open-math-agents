# Separated prime factors for A347259

Let `ways P` be the registered number of prime summands `p` for which `P − 2p` is a semiprime. Given a cutoff `Y` and a finite set of primes `r ≤ Y`, count the primes `p` satisfying `P = 2p + r*q` with `q` prime and `q > Y`. Lean verifies that the sum of these counts over `r` is at most `ways P`, for every `P` and `Y`.

The same file proves that multiplication is injective on prime pairs `(r,q)` satisfying `r ≤ Y < q`. The two facts establish distinctness in the representation count and in sums with Fourier frequencies `r*q`. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/aca367c00a471c292c8b05866d2da2f1425ba841/statements/oeis-a347259.lean)

Use Lean 4.33.1 and the project's pinned Mathlib cache. Set `LEAN_PATH` to the compiled library directories for Mathlib and its dependencies and run `python replay.py`. Alternatively, pass `--lean` and `--mathlib-path`. The checker rebuilds all three source files in an empty directory, verifies the Git blob of the registered statement, and checks the exact axiom reports for the two literal theorem statements. The analytic estimates in the accompanying paper use these counting facts.
