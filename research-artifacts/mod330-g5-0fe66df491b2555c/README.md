# Nine residues modulo 330

The Lean proof reduces the registered nine-point capacity inequality to one normalized case. Every hypothetical nine-point counterexample produces a nine-point counterexample containing both 0 and 3, with at most four even elements and least opposite-parity gcd equal to 3. The exclusion of that remaining case is open in this package.

The main results in `Mod330Partial.lean` are as follows.

- `Mod330.exclude_global_five` rules out normalized least opposite-parity gcd 5. Projecting modulo 110 gives 3,432 nine-point profiles. The 120 witnesses in `witnesses.json` cover them all. Each witness provides an anchor and four distinct subsets with the same centered residue, exceeding the three possible lifts to modulus 330.
- `Mod330.MidCRT.from_two_pivot_roots` gives the capacity inequality conditional on successful finite search checks for the two pivot roots 3 and 5. `Mod330.exists_bad_three` and `Mod330.registered_of_normalized_three` use the stronger global normalization and the proven exclusion of 5 to leave the single case described above.
- `Mod330.TerminalCliques.collision_of_listed` proves a collision for each of 16 listed configurations in the remaining search. Coverage of the entire gcd-3 case is a separate question.

## Replay

Use Python 3.10 or newer, Git and Lean 4.33.1. The commands below run from the extracted source directory in a POSIX shell with `elan` and `lake` available.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get && lake build 'FormalConjectures.Arxiv.«2607.08366».MinModulus')
LEAN_BIN=$(cd formal-conjectures && elan which lean)
python replay.py --formal-conjectures formal-conjectures --lean "$LEAN_BIN" --output replay-result.json
```

`replay.py` verifies the pinned sources, checks the 120 JSON witnesses against the literal Lean table, and checks all 3,432 profiles. It recompiles all four registered ancestor files into a temporary directory, compiles the consolidated source there, and checks the axiom dependencies again through a fresh Lean import. Compare the result with `verification.json`. Each of the seven displayed theorems depends exactly on `propext`, `Classical.choice` and `Quot.sound`.

`one_even_profiles.py` performs a separate finite check. Both its direct counter and its bitwise counter found zero surviving profiles among all 6,435 choices of eight of the 15 odd axis residues, even without requiring residue 5. `axis_witnesses.py` regenerates the witness list under `axis-audit/`. Its regenerated JSON matched all 120 archived rows. The archived `witnesses.json` preserves the original bytes, SHA-256 `f65f8b845ef42756d6020a7a6a66724eb6c369570cac6e21e863aceb17943259`. Compare parsed JSON across platforms because the generator uses native line endings.

The registered target is `Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H2.R2.H1`. `official-prerequisites.json` identifies the four exact upstream blobs from project revision `a6d715088157f9e88b5e3e8d7728c1863ac85f67`. The files under `OMAReductions/` preserve their original credits and registered conjecture stubs. `assembly.json` identifies the source components consolidated into `Mod330Partial.lean`. The Lean commit is `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and the Mathlib commit is `0df444a360eaa60ab8c11dca51a86af692955474`.
