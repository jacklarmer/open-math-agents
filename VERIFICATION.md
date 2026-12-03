# Verification

Write τ(n) for the number of positive divisors of n and F(c) for the number of positive integers n satisfying n = cτ(n). The README gives written proofs of the unboundedness and addition results. It cites Banks, Pollack and Pomerance for the existence of the prime families. The Lean proofs verify the elementary divisor estimates and the identity for a single prime pair.

## Lean proofs

The three sources compiled with Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Each of the six declarations below reported exactly `propext`, `Classical.choice` and `Quot.sound`. [Pinned Mathlib sources](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

| File | Declarations in namespace `TauSearch` | What Lean checked |
| --- | --- | --- |
| `TauProduct.lean` | `card_divisors_mul_le`, `sq_le_of_cubic` | τ(mn) ≤ τ(m)τ(n). For t > 0, the bounds t ≤ dτ(t) and τ(t)³ ≤ 64t imply t² ≤ 64d³. |
| `TauBound.lean` | `card_divisors_cube_le`, `solution_bound` | τ(n)³ ≤ 64n. Every positive solution of t = τ(ct) satisfies t² ≤ 64τ(c)³. |
| `SymmetricPairToggle.lean` | `symmetric_pair_toggle`, `symmetric_pair_toggle_of_gap` | For primes p < q with q−p dividing p−1, put B = (q−1)/(q−p), A = q(B−1), W = p^(A−1)q^(B−2). Then τ(Wt) = tB(B−1) for t = p and for t = q. The first declaration also accepts the identities pB = A+1 and q(B−1) = A directly when B ≥ 2. |

To replay on a POSIX shell with Git, elan and Lake, start in the directory containing this bundle. The commands use the pinned Mathlib checkout and a separate directory for newly built Lean objects.

```sh
sha256sum -c SHA256SUMS
export BUNDLE="$(pwd -P)"
export BUILD="$(mktemp -d)"
git clone https://github.com/leanprover-community/mathlib4.git "$BUILD/mathlib4"
cd "$BUILD/mathlib4"
git checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
lake exe cache get
mkdir "$BUILD/objects"
lake env sh -ec '
  export LEAN_PATH="$BUILD/objects:$LEAN_PATH"
  for m in TauProduct TauBound SymmetricPairToggle; do
    lean -j1 --root="$BUNDLE" -o "$BUILD/objects/$m.olean" "$BUNDLE/$m.lean"
  done
'
```

## Integer checks

Both programs use the Python standard library and were replayed with CPython 3.13.15. Run them from the bundle directory with assertions enabled.

```sh
python -B check_examples.py
python -B certify.py
```

`check_examples.py` verified n = 1944 and n = 3240 at c = 81, then checked 128 distinct quotient identities at a 637,976-bit index. For the prime pair (7, 13), it also searched the complete fibers for c = 7¹²·13^(E−1) and verified both branches of the addition formula.

| E | All t with t = τ(ct) |
| ---: | --- |
| 1 | 56, 84, 104, 156 |
| 2 | 117, 234, 252, 312 |
| 3 | 468, 504 |
| 4 | 520, 560, 672, 780 |

`certify.py` printed the following exact counts and the full list of multipliers t in each case. It uses the proved cutoff t ≤ ⌊√(64τ(c)³)⌋, sieves τ(t) up to that bound and uses t ≤ τ(c)τ(t) to shorten the remaining scan.

| c | F(c) |
| ---: | ---: |
| 503884800 | 7 |
| 1004193907488000 | 8 |
| 1483033824477756747000000 | 9 |
| 123534679256789400000000 | 10 |
