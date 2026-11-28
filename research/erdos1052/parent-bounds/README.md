# Sharper bounds for two simple-prime chains

The chain factors in `Erdos1052C18.masterU_48` allow a small improvement that applies in both branches of the exponent of 2. Write `f(q)=(q+1)/q` and `cap(q)=(q+1)/(q−1)`. The preceding source supplies the root factors and the master expression used for the numerical comparison. [Published beta weights and master expression](https://github.com/596050/open-math-agents/blob/d155ddcc68637767c15bac55b319144ac69488f8/research/erdos1052-20261128/MandatorySmoothCorrection.lean)

For a large simple parent prime `p`, all prime divisors of `p+1` divide `n`. The H2 small-prime list leaves only 3, 5, 7, 19 and 31 as possible odd divisors below 223. Each is simple and is already supplied by a different mandatory component, namely `5+1,19+1,223+1,607+1,3967+1`, respectively. Uniqueness of a simple prime's source therefore excludes all five from `p+1`. Also `p≡1 mod 3`, since 3 is already supplied by `5+1`.

For an odd prime `q` dividing `p+1`, put `m=(p+1)/q`. If `m<446`, write `m=2k` with `k<223`. Every prime divisor of `k` is 2 by the preceding restrictions. The only multipliers left by `p≡1 mod 3` in these four applications are 2, 8, 32 and 128.

| Child `q` | Possible small parent | Lower bound on `p+1` otherwise |
| ---: | ---: | ---: |
| 131071 | 4194271 | `128·131071` |
| 4194271 | none | `8·4194271` |
| 524287 | 1048573 | `8·524287` |
| 1048573 | none | `446·1048573` |

For the last row the four candidate parents are divisible by 5, 7, 5 and 13, respectively. In the 4194271 row the first candidate is `8388541=7·1198363`.

Using the usual simple-chain `cap` bound, the factors after the initial 131071 and 524287 become `f(4194271)·cap(8·4194271−1)` and `f(1048573)·cap(446·1048573−1)`. Each also dominates the tail for an alternative first parent or a terminated chain. The code checks these alternative bounds exactly.

The resulting numerator in `K/(1−D)` is

```text
K = 832155267849541083694999845221006155072197768511488
    /416096235067300612561619700335712141581451904296875 .
```

Thus the sufficient threshold `D<1−K/2` rises from approximately 0.000043575776883257434 to **0.000044703943372768346**. At the generic uncorrected `D=25000/(18749·24999)`, the refined expression still equals approximately 2.0000172696573126. A further discount greater than 0.000008634368089179702 would be sufficient. The file supplies local parent arithmetic and exact rational bounds. Connecting its explicit `Clean` hypotheses and chain caps to the full H2 theorem is a separate step.

The two mandatory simple primes 63463 and 131071 also cannot be supplied by the seed `2^a+1`. In fact 2 raised to the odd powers 31731 and 17 gives 1 modulo the respective primes. Were `2^a=-1`, raising to that same odd power would give both 1 and −1. The included Python checker verifies the two modular identities.

## Verification

From this directory, run the standard-library Python checker. In an environment with Lean 4.33.1 and the Mathlib version pinned by formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run Lean with Mathlib on `LEAN_PATH`.

```powershell
python -B check.py
lean -DautoImplicit=false -DrelaxedAutoImplicit=false BetaRefinement.lean
```

Both commands completed successfully. The Lean 4.33.1 axiom report in `audit.log` lists only `propext`, `Classical.choice` and `Quot.sound` for each of the four parent cutoffs and five rational conclusions.
