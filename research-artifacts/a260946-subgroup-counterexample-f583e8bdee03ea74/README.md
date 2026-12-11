# A counterexample to the subgroup bound in A260946.R1.H2

The reduction proposes an upper bound on the number of Pythagorean triples whose product falls in a particular subgroup modulo a prime. Take p = 12437 and q = 3109. Both are prime, p > 500, and ⌊p/2⌋ = 6218 = 2 × 3109. The distinct prime divisors of p − 1 = 4q are 2 and 3109, so the step's threshold is 8 × 2 × 3 = 48 < q. [Definition of H2](https://github.com/lefttosolve2/open-math-agents/blob/687255466bb2d94fdbb00d8bc296246c49bc789c/reductions/oeis-a260946.R1.lean#L16-L24)

Let T contain all integer triples with 0 < a < b < c < p and a² + b² = c². Let H contain the triples in T satisfying (abc)⁴ ≡ 1 (mod p). H2 asserts q|H| ≤ 2|T|. Counting gives 15,958 triples in T and 11 in H. The left side is 34,199 and the right side is 31,916.

Two enumerations obtain the same complete set. `enumerate_legs.py` loops over the ordered legs and tests each sum of squares by integer square root. `enumerate_euclid.py` uses the primitive legs m² − n² and 2mn with m > n > 0, coprime and of opposite parity, and includes every positive scale with hypotenuse below p. Each program tests the fourth-power condition separately.

Run `python verify.py` with Python 3.8 or later. It checks the hypotheses, compares every triple, checks the 11 qualifying triples, and prints the result recorded in [receipt.json](receipt.json). The complete list of sorted triples, encoded as ASCII `a,b,c` with a newline after each triple, has SHA-256 `b36da43731bc99c65e0f4448b0272b943718be4793860cc1ae23d9c066f81dc1`.

Sun's original existence conjecture holds at this prime. The triple (6, 8, 10) has product 480. Its powers with exponents (p − 1)/2 and (p − 1)/q have residues 12,436 and 9,372 respectively. Since neither residue is 1 and 2 and q are the only prime divisors of p − 1, the order of 480 is 12,436. [OEIS A260946](https://oeis.org/A260946)
