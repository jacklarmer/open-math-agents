# Turán limits for two unitary partition sequences

Let $a_n$ denote either A301981 or A301982, and put $G(z)=\sum_{k\ge0}a_kz^k$. At each positive integer $n$, there is a positive saddle $t_n$ where the distribution with masses $a_ke^{-kt_n}/G(e^{-t_n})$ has mean $n$. Write $\sigma_n$ for its standard deviation. The proofs use the registered coefficient functions and the absolutely convergent Euler-factor sums in `productMean` and `productSD`. [OEIS A301981](https://oeis.org/A301981) · [OEIS A301982](https://oeis.org/A301982)

For each sequence, Lean proves the unconditional limit

$$
\lim_{n\to\infty}\sigma_n^2\left(1-\frac{a_{n-1}a_{n+1}}{a_n^2}\right)=1.
$$

In particular, there exists $N$ such that $a_n^2>a_{n-1}a_{n+1}$ for every $n\ge N$. The four explicit Lean statements in `NativeTuranGuards.lean` give the Turán limit and eventual strict log-concavity separately for each registered sequence. The proofs concern the degree-two inequality. [Companion paper](https://github.com/jacklarmer/open-math-agents/blob/728fa5469c3d882e0507423cec42f5c41faf00a0/research/unitary-partitions/shape/HermiteAndToeplitz.md)

The first and second centered differences of the tilted masses are Fourier integrals with sine and cosine multipliers. Their scaled limits are the first and second Gaussian moments. Together with the local mass at the mean, these limits give the adjacent-coefficient ratio.

## Replay

Extract the ZIP. In a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`, using Lean 4.33.1, run

~~~sh
lake env python /path/to/extracted/replay.py
~~~

This rebuilds all 75 local modules from the bundled sources and checks their hashes and axiom reports. The resulting directory contains the compiler logs and `replay-receipt.json`. Use `--jobs 1` for lower memory use or `--output /path/to/new-directory` to choose the build location.

The independent verification compiled the eight shape modules in a fresh directory and checked the other 67 source and object identities against the earlier coefficient replay. The four explicit guards use `propext`, `Classical.choice` and `Quot.sound`. `manifest.json` identifies the origins and hashes of the sources, licenses and notices. The independent receipt, source snapshot and readback are in `verification/`. [Earlier signed coefficient release](https://github.com/jacklarmer/open-math-agents/releases/download/unitary-partition-lean-disproofs-c72dea756e1f/UnitaryPartitionCoefficientEquivalences.zip)
