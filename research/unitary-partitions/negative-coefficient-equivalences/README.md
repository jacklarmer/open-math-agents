# A lower-bound criterion for the Riemann hypothesis

For either registered partition sequence let $a(n)$ denote its coefficient. Take $B=(3\pi)^{2/3}/2$ for OEIS A301981 and $B=3\pi^{2/3}/2^{5/3}$ for A301982. For each sequence separately, Lean verifies that the Riemann hypothesis is equivalent to the following condition. For every $\epsilon>0$,

$$
\max\{B n^{2/3}-\log a(n),0\}=O_\epsilon(n^{1/4+\epsilon})
\qquad(n\to\infty).
$$

The endpoints are `UnitaryPartition.Lower.first_negative_error_iff_rh` and `UnitaryPartition.Lower.second_negative_error_iff_rh`. The deficit inside the maximum measures how far the logarithm of an individual coefficient falls below its main term.

There is also a separate lower-only criterion for each generating function. Write $L(t)=\log\sum_{n\geq0}a(n)e^{-nt}$ and set $A=\pi^2/6$ for A301981 or $A=\pi^2/8$ for A301982. Each of the two statements `first_negative_radial_iff_rh` and `second_negative_radial_iff_rh` says that RH is equivalent to $\max\{A/t^2-L(t),0\}=O_b(t^{-b})$ as $t\downarrow0$ for all $3/4<b<1$.

The forward implication follows from the two-sided coefficient estimate under RH. For the reverse implication, keep just the coefficient at the ceiling of the real saddle in the generating series. Its lower bound transfers to a lower bound for the radial logarithm. Applying Landau's theorem to a nonnegative function formed from the signed remainder extends its Mellin transform. A zeta zero to the right of the critical line would produce an uncancelled pole in the region of continuation. The finite initial Mellin integral used in this argument follows from absolute convergence at $s=5$.

The preceding release contains the two-sided and upper-only coefficient equivalences. Its signed source manifest records the registered definitions, earlier proof authors and dependencies. [Signed preceding release](https://github.com/jacklarmer/open-math-agents/commit/24973d711c936433eacb4d495019f4ca543657d5)

## Replay

Use Lean 4.33.1 and a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Extract this archive and run the following command in the Mathlib checkout.

~~~sh
lake env python /path/to/extracted/replay.py
~~~

The replay checks each source hash, builds all local modules in a fresh directory and validates the recorded axiom reports. Each independent endpoint guard expands the maximum and the sequence's original leading constant. The four equivalences use only `propext`, `Classical.choice` and `Quot.sound`. The manifest includes the module origins. The two original conjecture placeholders occur in the registered statement modules and are absent from the endpoint axioms.
