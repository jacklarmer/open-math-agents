# Erdős 1052, the single repeated component 3¹⁹

This local archive studies the helper step ending in `R1.H2.R1.H1.R1.H1.R1.H2.R1.H3`. The open goal asks for an absolute upper bound on the exponent of 2 in a unitary perfect number whose only repeated odd prime is 3 and whose 3-adic valuation is 19.

## Results

* The [Lean theorem](Seventeen.lean) forces **17 to divide every candidate**, with no condition on the exponent of 2. The forced component first gives the lower bound 12 on that exponent. The [bottom-up proof](forcing-17.md) combines unique sources for simple prime factors with Graham's chain-abundancy method.
* [The six new exponent exclusions](refinement/UnitarySieve.lean) prove that the 2-adic exponent cannot be an odd multiple of 269, 292, 347, 353, 383, or 2²¹. Together with @adammcarter's prior sieve, the only surviving odd-multiple divisors up to 400 are 1, 3, and 4. The new exclusions do not settle the possible odd exponents, the class 4 modulo 8, or the exponents divisible by 2²⁰.
* The [exact Python calculation](abundance_dp.py) forces at least two of 47, 53, and 71. When the exponent is 4 modulo 8, both 47 and 53 are forced. The program bounds every chain that passes its finite cutoff of 500,000, so the conclusion applies to arbitrary candidate sizes. It uses integer upper rounding and rational arithmetic. Two explicitly checked partial prime supports survive this bound with residual relative deficits below one part in a billion. Neither support is a unitary perfect number.

## Verification and attribution

The original finite balance is

$$
(2^a+1)(3^{19}+1)\prod_{p\in P}(p+1)=2^{a+1}3^{19}\prod_{p\in P}p.
$$

Here $P$ consists of simple odd prime divisors other than 3. The formal sources use Lean 4.33.1, the pinned Mathlib, and the original Erdős 1052 definitions from formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The existing reduction supplies this balance and the original exponent sieve. [Original reduction by @adammcarter](https://github.com/lefttosolve2/open-math-agents/blob/8343e0656e065b3075507476deea8ebc588c887c/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.lean)

S. W. Graham proved the squarefree-odd-part case using chains terminating at Mersenne primes. The repeated component here yields extra terminal primes of the form $2^b3^c-1$. The valuation of 3 controls their number. [Graham, *Unitary perfect numbers with squarefree odd part* (1989)](https://www.fq.math.ca/Scanned/27-5/graham.pdf)

The finite factor chains use Cunningham factors and verify 29 Lucas prime certificates and the required divisibilities in Lean. [Cunningham Project tables](https://homes.cerias.purdue.edu/~ssw/cun/)

The exact Python certificate needs only the Python standard library and runs with `python abundance_dp.py`.

The Lean endpoints are `E1052Support.seventeen_dvd_of_unitary19` and `E1052Residual.unitary_excludes_residue`. To replay all modules, run `python verify.py --lean PATH_TO_LEAN` with the pinned libraries and original reduction on `LEAN_PATH`. The [axiom checks](Audit.lean) and their [recorded output](audit.txt) cover the two endpoints, the finite-balance theorem, and the leaf and tail estimates. The additional divisibility conclusions for 47, 53, and 71 have an exact Python certificate.
