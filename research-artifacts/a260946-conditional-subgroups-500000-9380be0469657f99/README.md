# Restricting the A260946 subgroup count to small-prime survivors

We tested the A260946 reduction for every prime `500 < p ≤ 500000` with composite `⌊p/2⌋`. If `s` counts the distinct prime factors of `p−1`, then 29,559 primes had a prime divisor `q` of `p−1` exceeding `8s(s+1)`, giving 31,135 eligible pairs. The original subgroup estimate failed at 14 pairs. The proposed weaker estimate restricted to small-prime survivors held at all 31,135 pairs. These are finite computations. [Registered H1 and H2](https://github.com/lefttosolve2/open-math-agents/blob/687255466bb2d94fdbb00d8bc296246c49bc789c/reductions/oeis-a260946.R1.lean#L5-L24) · [Earlier census through 200,000](https://github.com/jacklarmer/open-math-agents/blob/aea8ff176a87b2b866fa2ca3b478a96dfb8c8b98/research-artifacts/a260946-subgroup-survey-200000-406534e04a942dac/README.md)

Let `T` contain all positive integer triangles `a<b<c<p` with `a²+b²=c²`. For each `q`, let `Bq` contain the triangles satisfying `(abc)^((p−1)/q) ≡ 1 mod p`. Let `G` contain the triangles that escape `Br` for every prime divisor `r ≤ 8s(s+1)` of `p−1`. The registered H2 requires `q |Bq| ≤ 2 |T|`. Restricting the left side gives `q |G ∩ Bq| ≤ 2 |T|`. At every pair satisfying the original bound the restricted bound follows by inclusion. Both algorithms checked the restricted count explicitly at each of the remaining 14 pairs.

| p | q | (p−1)/q | Triangles | Hits | Hits in G |
|---:|---:|---:|---:|---:|---:|
| 12,437 | 3,109 | 4 | 15,958 | 11 | 5 |
| 55,733 | 13,933 | 4 | 84,759 | 13 | 6 |
| 77,237 | 19,309 | 4 | 121,467 | 13 | 4 |
| 80,527 | 13,421 | 6 | 127,207 | 19 | 5 |
| 136,733 | 34,183 | 4 | 227,516 | 15 | 6 |
| 193,147 | 32,191 | 6 | 332,019 | 21 | 10 |
| 220,589 | 55,147 | 4 | 383,893 | 15 | 6 |
| 231,317 | 57,829 | 4 | 404,235 | 14 | 8 |
| 341,477 | 85,369 | 4 | 618,005 | 15 | 9 |
| 345,413 | 86,353 | 4 | 625,712 | 15 | 9 |
| 357,653 | 89,413 | 4 | 649,886 | 17 | 7 |
| 358,109 | 89,527 | 4 | 650,771 | 16 | 6 |
| 363,989 | 90,997 | 4 | 662,415 | 17 | 7 |
| 468,509 | 117,127 | 4 | 871,411 | 16 | 10 |

At `p = 357653`, the ratio `q |Bq| / |T|` equals `1520021/649886 ≈ 2.338904`, the largest in this range. Even allowing `7/3` in the original bound fails, since `3 × 1520021 − 7 × 649886 = 10861`.

The restricted estimate fits the reduction’s counting argument. If every triangle in `G` failed to be a primitive root, the sets `G ∩ Bq` for the large prime divisors `q` would cover `G`. Thus their cardinalities suffice for the union bound. The general validity of the restricted estimate remains open.

## Reproduction

Run `python scan.py 500000` with NumPy. The program uses Euclid’s parametrization including scaled triples, computes a primitive root for each prime modulus and tests each volume against the corresponding subgroup. `scan-500000.json` records all failures and the digest of the 31,135 ordered count rows.

Run `python diagnostics.py scan-500000.json` to check every exceptional row and its conditional count against `diagnostics-500000.json`. The second enumeration generates primitive triples via the three Berggren transformations, scales each primitive triple and directly computes the relevant modular powers. The joint check compares this result with the Euclidean subgroup-table method. Both agree on the unrestricted and restricted counts at every exceptional pair.
