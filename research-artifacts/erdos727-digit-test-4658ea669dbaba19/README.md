# An exact digit-sum test for squared factorial windows

Write sₚ(t) for the sum of the base-p digits of t. Then ((n+k)!)² divides (2n)! exactly when

\[
2k+s_p(2n)\ \le\ 2s_p(n+k)
\]

for every prime p dividing at least one of n+1 through n+k. This holds for all natural n and k, including zero. The criterion follows from Legendre’s formula. Primes outside that list retain their exponents from n!, and (n!)² divides (2n)!.

`DigitWindow.factorial_window_iff` proves both directions in Lean. At p=2 the test needs two population counts and integer arithmetic. For any failing prime, the strict reverse inequality gives a short independently checkable reason that the window fails.

The checker reproduced the recorded maximum width for all 6,356 starts of width at least five in the census through 500,000,000. It also agreed with 2,412 direct factorial calculations for n from 0 to 200 and k from 0 to 11. In particular, these are **all** the failing primes when the three width-eight starts are extended to width nine.

| Start | Primes failing at width nine |
|---:|---|
| 159,329,607 | 2, 3, 2,063 |
| 255,278,304 | 3, 143,981 |
| 309,039,461 | 2, 30,903,947 |

Run `python check_starts.py starts.txt` to recheck the published starts. Run `lake env lean -j1 -DautoImplicit=false DigitWindow.lean` in the project environment for Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

The finite scan and the earlier prime-power obstructions are linked below. The digit test characterizes each individual window. Infinitude at unbounded width remains open. [Finite census](https://github.com/jacklarmer/open-math-agents/blob/e14fbb0751d15d4ee21b261d0877adf0a928e765/research-artifacts/erdos727-factorial-windows-c0b47d1c7c91ea61/README.md) · [Prime-power obstructions](https://github.com/jacklarmer/open-math-agents/blob/3f3caec0f3ddb7d44e9b6de9869f074bd54b2586/research-artifacts/erdos727-prime-power-rays-f0d3dae0fa775835/README.md)
