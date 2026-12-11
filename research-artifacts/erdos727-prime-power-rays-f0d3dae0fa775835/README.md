# Prime-power obstructions to squared factorial windows

Let a positive integer n qualify at width k when ((n+k)!)² divides (2n)!. Write n = pᵃm for a prime p. For every pᵇ dividing k!, qualification forces p²ᵇ to divide the central binomial coefficient C(2m,m). The entire progression pᵃm therefore inherits the same obstruction from m.

In base two, the sum of the binary digits of m must be at least 2b. Consequently m ≥ 2²ᵇ − 1. In particular, a qualifying width-four start has odd part at least 63 and at least six binary ones. At width eight these bounds become 16,383 and fourteen binary ones. These are necessary conditions for qualification.

The Lean file also proves a bound that depends on the actual window. Whenever pᵃ divides n and pᵇ divides the product (n+1)⋯(n+k), one has pᵃ⁺²ᵇ ≤ 2n. The first a digit positions contribute no carries when adding n to itself in base p. The squared factor from the window requires a further 2b carries.

The proofs use Mathlib's Kummer and Legendre theorems. The equivalence between the factorial condition and divisibility of C(2n,n) by the squared window product appeared previously in @Katsurado's work on this problem. [Project discussion](https://lefttosolve.com/p/Erdos727.erdos_727.R1.H4)

Run `lake env lean -j1 -DautoImplicit=false FactorialWindowRay.lean` with the project's Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. All nine theorems report only the three axioms allowed by the project. Run `python audit.py` to repeat the small exact-integer checks.
