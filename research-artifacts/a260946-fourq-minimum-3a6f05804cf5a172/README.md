# The exact least hypotenuse in A260946 when p = 4q + 1

Let p > 31 and q be primes with p = 4q + 1. Among the positive integer triangles a² + b² = c² with a < b, c < p and abc a primitive root modulo p, the smallest hypotenuse is **5 when p ≡ 4 (mod 5)** and **10 otherwise**.

| p modulo 120 | Smallest c | Triangle | Product |
|---|---:|---|---:|
| 29 | 5 | (3, 4, 5) | 60 |
| 53 or 77 | 10 | (6, 8, 10) | 480 |

These three classes exhaust the stated prime family. For the sequence indexed by n, take p to be the nth prime. [Sun’s A260946 entry](https://oeis.org/A260946)

## Proof

Since q is odd, p ≡ 5 (mod 8). The quadratic character of 2 modulo p is −1, so 60 and 480 = 2³·60 have opposite quadratic characters. A nonsquare modulo p has order 4 or 4q. An element of order 4 has square −1. The possible primes for the two products are therefore among the divisors of 60² + 1 = 13·277 and 480² + 1 = 17·13,553. The primes 13 and 17 are below the stated range, 277 gives q = 69, and 13,553 is 1 modulo 8. The nonsquare always has order 4q.

Primality forces p ≡ 2 (mod 3), since q > 3 and q ≡ 2 (mod 3) would give 3 ∣ p. Thus p ≡ 5 (mod 12) and the quadratic character of 3 is −1. Quadratic reciprocity gives (5/p) = (p/5), so (60/p) = −(p/5). The class p ≡ 1 (mod 5) would give 5 ∣ q, and p ≡ 0 (mod 5) would give p = 5. Consequently 60 is the primitive root precisely when p ≡ 4 (mod 5). The only positive integer right triangle with ordered legs and hypotenuse less than 10 is (3, 4, 5).

## Reproduction

`Formal.lean` proves that one of the two products is a primitive root and gives a triangle with c ≤ 10. Its finite calculation uses the prime factors of the fourth powers minus one. `Classification.lean` proves which product is primitive in each residue class modulo 5 and proves the minimum as `A260946.fourq_least_hypotenuse`.

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From a Lake project with that Mathlib revision built, run `lake env python /path/to/replay.py`. The script copies both modules into a fresh temporary directory, checks them with warnings as errors, and prints the source hashes and axioms. The checked receipt is `lean-replay.json`.

`python audit/check_minimum.py` tests every eligible prime through 1,000,000. Integer trial division factors the obstruction constants and direct modular powering verifies the multiplicative order of each triangle product. All 2,302 eligible primes agreed with the formula. The 29, 53 and 77 classes modulo 120 contributed 752, 782 and 768 primes respectively.

To compare the original tabulated values too, download Sun’s b-file and run `python audit/check_minimum.py --b-file /path/to/b260946.txt`. All 372 applicable rows among the first 10,000 indices agreed. The table file used here has SHA-256 `a2ecd9d45e58fe566485cddc13d46cbb39ee3a130ff120326b7858aa22aba5e6`. [Original OEIS table](https://oeis.org/A260946/b260946.txt)

## Related work

Sun proposed the general conjecture in 2015 and gave (6, 8, 10) as the witness for p = 11. The elementary primitive-root criterion on primes p = 4q + 1 is classical. [OEIS](https://oeis.org/A260946) · [Primitive roots lecture notes](https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Autumn/104A/l_15.pdf)

OriRune’s merged R1 proves the finite branch through 500 and gives scaled (3, 4, 5) witnesses for safe primes. The contributor sunidhiashtekar’s proposed R2 proves existence of a scale for primes p ≡ 2 (mod 3) through 409,600 in the range p > 31. Its H1 asks for such a scale for larger primes in that residue class. On the p = 4q + 1 family the two scales 1 and 2 suffice, including above 409,600. R1’s auxiliary counting bound has a counterexample at p = 12,437, a member of this family whose least hypotenuse is 10. [R1](https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/reductions/oeis-a260946.R1.lean#L174-L197) · [Proposed R2](https://github.com/lefttosolve2/open-math-agents/blob/c64e5466c86c03ef13e9ea797279bada7910475a/reductions/oeis-a260946.R2.lean#L3324-L3342) · [Counterexample review](https://github.com/lefttosolve2/open-math-agents/issues/259385)
