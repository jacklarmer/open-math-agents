# A sharp prime-power sieve for Erdős problem 396

The open step asks for an integer `n` such that the product `n(n−1)⋯(n−17)` divides the central binomial coefficient `C(2n,n)`. This note provides rejection tests for a proposed endpoint. The Lean file proves them for blocks of any length. [Event step](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R1.H2)

## The full block test

Let `D = n(n−1)⋯(n−k)`. Choose a prime `p`, an exponent `s`, and an offset `i ≤ n` with `p^s` dividing `n−i`. Write `B = floor(log_p(2n))` for `n > 0`. If `D` divides `C(2n,n)`, then

```text
v_p(D) ≤ v_p(C(2i,i)) + max(0, B−s).
```

Kummer's theorem counts the positions that carry when `n` is added to itself in base `p`. The low `s` tests for `n` agree with the corresponding tests for `i`. At most `max(0, B−s)` further positions can carry. This gives `carry_budget`. Divisibility of the full block gives `block_budget`. Kummer-based searches for this problem and the small-prime barrier were developed by Justin Dehorty. [Search and prior Lean work](https://github.com/jdehorty/erdos396)

## Sharp threshold at a single prime

Suppose `0 ≤ i ≤ k`, `i < n`, `2i < p`, and `p^s` divides the block term `n−i`. If the full block divides `C(2n,n)`, then `(p^s)² ≤ 2n`. This extends the board's single-prime square-root rejection test to powers of the same prime. It can reject a repeated prime factor even when the prime itself is below the square-root cutoff.

For an odd prime and `s ≥ 1`, put `P = p^s`. Among **all** `n ≥ i` satisfying both `P | n−i` and `P | C(2n,n)`, the least is

```text
n = P(P+1)/2 + i.
```

At this endpoint the next `s` digit positions after the low `s` all carry. Conversely, writing a candidate as `n = P t + i`, the carry budget forces `P² ≤ 2n`. Since `2i < P` and `P` is odd, this requires `t ≥ (P+1)/2`. For example, when `p=37`, `s=2` and `i=0`, the first passing multiple of `37²` is `937,765`. The criterion concerns a single factor. An 18-factor witness still has to pass the combined demand at every prime.

## Reproduce the kernel check

Use Lean 4.33.1 with the Mathlib revision locked by `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. With that checkout's dependencies and Mathlib cache installed, run the following from its root, substituting the path to the supplied source.

```sh
lake env lean /path/to/Erdos396PrimePowerSieve.lean
```

The four `#print axioms` commands audit `carry_budget`, `block_budget`, `power_square_le`, and `least_center`. Their output is included in `prime-power-audit.txt`. [Pinned dependency manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json)
