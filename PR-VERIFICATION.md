# Independent verification of Shubham Phal’s proof

Shubham Phal’s submission proves that for each nonnegative integer k, infinitely many positive integers c have exactly k positive solutions of n = cτ(n). We independently compiled the submitted Lean source and checked both the project target and this stronger theorem against the explicit divisor-count definition. The GitHub API snapshot taken on December 3, 2026, by 10:20 UTC recorded the pull request as open and unmerged. The audited Git commit contains no signature header. [Pull request #185956](https://github.com/lefttosolve2/open-math-agents/pull/185956) · [Immutable source at the stronger theorem](https://github.com/shubhamphal/open-math-agents/blob/9c2e330b103e529a566f9ff75c7205c0d934b47f/proofs/mo-467751.lean#L8677)

Both inputs below were used byte-for-byte from commit `9c2e330b103e529a566f9ff75c7205c0d934b47f` of `shubhamphal/open-math-agents`.

| Input | Git blob | SHA-256 |
| --- | --- | --- |
| `proofs/mo-467751.lean` (508,496 bytes) | `81b3b606a64a63d75fcc15c4a9365bade591128c` | `168e88b90cbfa38fa06580f1693e59382b3cd7b53a4048fc542b6374193a342c` |
| `statements/mo-467751.lean` (1,347 bytes) | `38b868d47b0a85757b9711b3ca8f60f195cf6a1f` | `e4008fc8393b3d38c78ce7e7817a28d8ae7ba5d4c0e6ec68df79c13ae5e60cde` |

The submitted catalog specifies FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, which pins Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. The compiler used for verification was Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` on Windows x86-64. A single Lean thread finished with synchronous elaboration and a 6,144 MB memory limit. An initial run with a 4,500 MB limit exhausted its budget.

The statement file has the project’s expected `sorry` in its declaration of the target. The separate guard type-checks the submitted proofs against the two explicit propositions and prints their transitive axioms. All three printed declarations reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The captured output is `pr-axioms.txt` (SHA-256 `2dcc7b7d0bf797a7d7530a8f0cf7701e89f074161abd9855507a12d58faf773d`). The guard source is `PriorGuard.lean` (SHA-256 `a577edb13cb58046b0d45204bf57379807f35040d8fe0301c0aa453013aa7d7f`).

## Reproduction

Start from the bundle directory with a built checkout of the pinned Mathlib available and set `MATHLIB` to its absolute path. These POSIX shell commands fetch the two source files at the audited commit and check their hashes before invoking Lean.

```sh
export REPLAY="$(mktemp -d)"
mkdir -p "$REPLAY/OMAStatements"
cp PriorGuard.lean "$REPLAY/Audit.lean"
BASE="https://raw.githubusercontent.com/shubhamphal/open-math-agents/9c2e330b103e529a566f9ff75c7205c0d934b47f"
curl -fsSL "$BASE/proofs/mo-467751.lean" -o "$REPLAY/Candidate.lean"
curl -fsSL "$BASE/statements/mo-467751.lean" -o "$REPLAY/OMAStatements/S_mo_467751.lean"
(
  cd "$REPLAY"
  printf '%s\n' \
    '168e88b90cbfa38fa06580f1693e59382b3cd7b53a4048fc542b6374193a342c  Candidate.lean' \
    'e4008fc8393b3d38c78ce7e7817a28d8ae7ba5d4c0e6ec68df79c13ae5e60cde  OMAStatements/S_mo_467751.lean' \
    'a577edb13cb58046b0d45204bf57379807f35040d8fe0301c0aa453013aa7d7f  Audit.lean' | sha256sum -c -
) || exit 1
cd "$MATHLIB"
test "$(git rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474 || exit 1
lake env sh -ec '
  export LEAN_PATH="$REPLAY:$LEAN_PATH"
  export LEAN_NUM_THREADS=1 MIMALLOC_EAGER_COMMIT=0
  for m in OMAStatements/S_mo_467751 Candidate Audit; do
    lean -j1 -M 6144 -DElab.async=false -DmaxErrors=4 --root="$REPLAY" \
      -o "$REPLAY/$m.olean" "$REPLAY/$m.lean"
  done
'
```
