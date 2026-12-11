# The exact least hypotenuse in A260946 for Fermat primes

For every prime $p=2^{2^m}+1>31$, the least hypotenuse $c<p$ of a positive integer right triangle whose side product is a primitive root modulo $p$ is **15**. The triangle (9, 12, 15) attains it. In the scaled (3, 4, 5) family used in the project’s proposed reduction R2, this gives the scale $t=3$. [Sun’s A260946](https://oeis.org/A260946) · [Proposed reduction by sunidhiashtekar](https://github.com/lefttosolve2/open-math-agents/blob/c64e5466c86c03ef13e9ea797279bada7910475a/reductions/oeis-a260946.R2.lean#L3324-L3342)

Every such prime is 1 modulo 8, 2 modulo 3, and 2 modulo 5. It is 4 or 10 modulo 13, both quadratic residues. Quadratic reciprocity therefore gives characters +1, −1, −1 and +1 for 2, 3, 5 and 13, respectively. The product $1620=18^2\cdot5$ has character −1. Since $p-1$ is a power of two, a nonsquare has multiplicative order $p-1$.

Below 15 the only triangles with ordered positive integer legs have hypotenuses 5, 10 and 13. Their products are 60, 480 and 780, all quadratic residues under these congruences. Thus none gives a primitive root, which proves minimality.

## Verification

`FermatWitness.lean` proves the residue classes and the order of 1620. `FermatMinimum.lean` proves the lower bound for all primes meeting the indicated congruences. `FermatExact.lean` proves `A260946.fermat_least_hypotenuse` for the full stated family. `Formal.lean` and `Classification.lean` supply the shared definition of admissible hypotenuses and its dependencies from the separately archived two-prime result. [Earlier source](https://github.com/jacklarmer/open-math-agents/blob/ce25223b9bdee76e39f05a0662dffbbfc4985460/research-artifacts/a260946-fourq-minimum-3a6f05804cf5a172/README.md)

Use a Lake environment with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Run `lake env python /path/to/replay.py` to rebuild all five modules in a temporary directory, check the source hashes and audit the theorems’ axioms. The recorded results are in `lean-replay.json`.

Sun’s original table already records 15 at the primes 257 and 65,537. `python audit_values.py` independently checks the two values and every smaller candidate by direct modular exponentiation. With a local copy of Sun’s table, `python audit_values.py --b-file /path/to/b260946.txt` also compares entries 55 and 6,543. [Sun’s table](https://oeis.org/A260946/b260946.txt)
