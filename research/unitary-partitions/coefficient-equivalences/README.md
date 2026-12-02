# Coefficient criteria for the Riemann hypothesis

Let $a(n)$ be OEIS A301981 or A301982, and write $E(n)=\log a(n)-B n^{2/3}$. Use $B=(3\pi)^{2/3}/2$ for A301981 and $B=3\pi^{2/3}/2^{5/3}$ for A301982. The Lean proofs use the coefficient functions defined in the original Left to Solve statements. [A301981](https://oeis.org/A301981) · [A301982](https://oeis.org/A301982)

For each sequence separately, the Riemann hypothesis is equivalent to each of the following bounds as $n\to\infty$.

- For every $\varepsilon>0$, $|E(n)|=O_\varepsilon(n^{1/4+\varepsilon})$.
- For every $\varepsilon>0$, $\max(E(n),0)=O_\varepsilon(n^{1/4+\varepsilon})$.

The full-error proof also gives an unconditional coefficient asymptotic. Put $G(z)=\sum_{k\ge0}a(k)z^k$ and $L(t)=\log G(e^{-t})$. There are positive saddles $t_n$ at each positive integer $n$ satisfying $-L'(t_n)=n$. With $\sigma_n$ the standard deviation under the tilted law $a(k)e^{-kt_n}/G(e^{-t_n})$, one has

$$
a(n)\sim\frac{G(e^{-t_n})e^{nt_n}}{\sqrt{2\pi}\,\sigma_n}.
$$

The Lean saddle formulas express the mean and standard deviation through the absolutely convergent Euler-factor sums in `productMean` and `productSD`. The equation $-L'(t_n)=n$ is the derivative interpretation of that mean.

The source file `NativeQuarterGuards.lean` states both full-error equivalences and both saddle formulas with their registered coefficients and constants. The file `ExactPositiveIff.lean` states the positive-part equivalences in the same explicit form. The source manifest identifies the origin of every module. Each exact guard depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Replaying the proofs

Extract the ZIP. In a built Mathlib checkout at revision `0df444a360eaa60ab8c11dca51a86af692955474`, using Lean 4.33.1, run

~~~sh
lake env python /path/to/extracted/replay.py
~~~

The command checks the pinned dependencies, hashes the sources, and compiles every included Lean module into a new directory. It checks the complete printed axiom reports against the independent proof runs. The directory contains one compiler log per module and `replay-receipt.json`. Use `--jobs 1` to lower memory use or `--output /path/to/new-directory` to choose the destination.

The registered statements retain their original conjecture placeholders. The proved endpoint axiom reports are recorded in `manifest.json`. The complete license and source notices accompany the proofs in `NOTICE.txt` and `licenses/`.
