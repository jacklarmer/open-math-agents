# A shifted-exponent bound for unitary perfect numbers

Let $n$ be unitary perfect, let 3 be its only repeated odd prime, and suppose $v_3(n)=11$. Write $a=v_2(n)$ and assume $a$ is odd. For each divisor $b\ge5$ of $a$ for which $(2^b+1)/3$ is prime, Lean proves

$$
v_3(b-2)+W(b-2)\le6,
$$

where $W(t)$ counts prime factors congruent to 2 modulo 3 with multiplicity. For $b\ge12$, Lean also proves that adding $v_3(a)$ to the left side preserves the bound. Taking $b=a$ gives the restriction for a prime quotient of the full two-component. Taking a proper divisor gives a restriction even when the full quotient is composite. The uniform upper bound on $a$ remains open. [Left to Solve target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1)

For example, the prime exponent candidate $a=1{,}015{,}627$ has $a-2=13\cdot5^7$. The bound excludes a unitary perfect number in this branch having that exponent and a prime quotient $(2^a+1)/3$.

## Why six

For a prime seed $q=(2^b+1)/3$, the identity $3(q+1)=4(2^{b-2}+1)$ transmits odd prime factors to the successor $q+1$. Its 3-adic valuation is $v_3(b-2)$. Each prime congruent to 2 modulo 3 in $2^{b-2}+1$ contributes another factor of three through its own successor. The simple-prime balance prevents repeated charges. The fixed successors of 5, 17, and 83 account for four units, leaving six after the compulsory factor of three in $2^a+1$. The original exponent-counting argument bounds $W(b-2)$ by these charges. [Original multiplicity argument](https://github.com/lefttosolve2/open-math-agents/pull/40532) · [Earlier exponent layers](https://github.com/lefttosolve2/open-math-agents/pull/40071) · [Forced prime 5](https://github.com/lefttosolve2/open-math-agents/pull/35627)

## Files and verification

- [ShiftedMultiplicity.lean](ShiftedMultiplicity.lean) proves the bound from the unitary-product identity. It imports [CheckedExponentBudget.lean](https://github.com/jacklarmer/open-math-agents/blob/60d5e0db026d68bea2234ea95cf1a105c1026d76/research/Erdos1052/odd-multiplicity/CheckedExponentBudget.lean).
- [UnitaryShiftApplication.lean](UnitaryShiftApplication.lean) states the result directly for a unitary perfect number. The declarations are `ShiftSeed.divisor_seed_weight` and `ShiftSeed.divisor_shift_six`.
- [Simultaneous proof](simultaneous-proof.txt) gives a written proof that counts several distinct prime quotients together. The Lean declarations cover one quotient at a time.

To reproduce the checks, use the project's Lean 4.33.1 environment. Put `CheckedExponentBudget.lean` and the two source files in one directory on `LEAN_PATH`. Build `CheckedExponentBudget.olean`, then `ShiftedMultiplicity.olean`, using `lake env lean -o NAME.olean NAME.lean`. Check the application with `lake env lean UnitaryShiftApplication.lean` in the project environment containing the merged reductions, including [the source that forces 5](https://github.com/lefttosolve2/open-math-agents/blob/fe000f185cef2553aefdaf7606e6ca4f289c8b04/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.lean).
