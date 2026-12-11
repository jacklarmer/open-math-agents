# A counterexample to A260946 reduction hypothesis H2

At the prime 12,437, the registered hypothesis H2 implies 34,199 ≤ 31,916. This archive proves the exact negation `¬ OMA.R_oeis_a260946_R1.H2` in Lean.

For this prime, the integer half is 6,218 and the distinct prime divisors of 12,436 are 2 and 3,109. Thus the divisor q = 3,109 exceeds the threshold 8 × 2 × 3 = 48. The exponent (p − 1)/q is 4.

H2 counts ordered integer triples (a,b,c) with 0 < a < b < p, c < p and a² + b² = c². It claims that q times the number of triples satisfying (abc)⁴ = 1 modulo p is at most twice the total number of triples.

- `Param.lean` proves that each such triangle is a multiple of a primitive Euclidean triple with coprime, opposite-parity parameters 0 < n < m < 112.
- `Card.lean` bounds the number of triangles by summing ⌊12,436/(m²+n²)⌋ over those parameter pairs. Lean checks that the sum is 15,958. The upper bound only requires covering the triangles.
- `Hits.lean` exhibits eleven distinct triples passing the fourth-power test. `Disproof.lean` instantiates the registered hypothesis and derives the contradiction 3,109 × 11 > 2 × 15,958.
- The two Python enumerators agree on the complete set of triangles and give exact counts of 15,958 and 11. Run `python enumeration/verify.py` to reproduce the counts and all eleven witnesses.

Sun’s original primitive-root conjecture holds at this prime. The triangle (6,8,10) has product 480. Modulo 12,437 its powers with exponents 6,218 and 4 are 12,436 and 9,372 respectively. Neither is 1, so 480 has multiplicative order 12,436. The companion `ParentWitness12437.lean` proves the witness in Lean.

Use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From a Lake project with those dependencies built, run `lake env python /path/to/replay.py`. The original statement and reduction modules are bundled verbatim. The theorem’s recorded axioms appear in `verification.json`.

Reviewers with the project’s original reduction module already built can check `standalone/A260946H2.lean` directly. It collects the four disproof modules into one file and checks the type of the result against the registered H2.
