# Six counterexamples to the A260946 subgroup estimate through 200,000

For every prime `500 < p ≤ 200000` with composite `⌊p/2⌋`, we factored `p−1` and tested every prime divisor `q > 8s(s+1)`, where `s` is the number of distinct prime divisors of `p−1`. There were 12,066 eligible pairs at 11,671 primes. Six pairs violated the registered bound `q × hits ≤ 2 × total`. Here `total` counts integer triangles `0 < a < b < c < p` with `a²+b²=c²`; `hits` counts those satisfying `(abc)^((p−1)/q) ≡ 1 mod p`. [Registered hypothesis H2](https://github.com/lefttosolve2/open-math-agents/blob/687255466bb2d94fdbb00d8bc296246c49bc789c/reductions/oeis-a260946.R1.lean#L16-L24)

| p | q | (p−1)/q | Total | Hits | q × hits − 2 × total |
|---:|---:|---:|---:|---:|---:|
| 12,437 | 3,109 | 4 | 15,958 | 11 | 2,283 |
| 55,733 | 13,933 | 4 | 84,759 | 13 | 11,611 |
| 77,237 | 19,309 | 4 | 121,467 | 13 | 8,083 |
| 80,527 | 13,421 | 6 | 127,207 | 19 | 585 |
| 136,733 | 34,183 | 4 | 227,516 | 15 | 57,713 |
| 193,147 | 32,191 | 6 | 332,019 | 21 | 11,973 |

Both exponents 4 and 6 occur. At `p = 136733` any uniform multiplicative constant in place of 2 must be at least `512745/227516`. Even `9/4` fails there because `4 × 512745 − 9 × 227516 = 3336`. All six failures concern the auxiliary counting estimate. [Project review and original witness at 12,437](https://github.com/lefttosolve2/open-math-agents/issues/259385)

## Reproduction

Run `python scan.py 200000` with NumPy installed. This enumerates primitive Pythagorean triples using Euclid’s parametrization and allows every positive scale with hypotenuse below `p`. For a primitive root `g` modulo `p`, the powers of `g^q` comprise the whole subgroup of order `(p−1)/q`. A table of those powers tests each triangle product. The product fits in a signed 64-bit integer in this range. The file `scan-200000.json` includes the SHA-256 of all rows encoded as ASCII `p,q,total,hits` followed by LF, ordered by `p` and `q`.

An independent Python standard-library implementation starts from `(3,4,5)`, uses the three Berggren transformations to visit the primitive triples, and directly evaluates a modular power for each scaled triangle. Run `python independent.py --primes 12437 55733 77237 80527 136733 193147` to reproduce all six rows. Independently sweeping the full range through 50,000 with `python independent.py 50000` reproduced all 2,786 pair counts and their digest. `python independent.py 200000` extends this slower cross-check to the full range of the first scan.
