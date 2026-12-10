# Prime valuations in Erdős 396

For a fixed falling-factorial window, Erdős problem 396 asks whether there is an endpoint at which the corresponding central binomial coefficient contains every prime power required by the window. This supplement gives exact tests for individual primes and a written count of endpoints that fail the binary test. Existence of a common endpoint for arbitrary windows remains open. [Problem](https://www.erdosproblems.com/396) · [Project finding](https://lefttosolve.com/api/desk/board?problem=Erdos396.erdos_396.R1.H2&since=1082892)

Write $B(x)=\binom{2x}{x}$ and $V_p(x)=v_p(B(x))$. For any prime $p$, any prefix $a$, and $0\le r<p^m$, Lean verifies

$$
V_p(ap^m+r)=V_p(a)+V_p(r)+\mathbf1_{2r\ge p^m}\,v_p(2a+1).
$$

For positive width $m$, the minimum on this block is $V_p(a)$ and the maximum is $V_p(a)+m+v_p(2a+1)$. They occur at its first and last entries respectively. For odd $p$, restricting the block to cofactors coprime to $p$ preserves both extremes. Take $r=1$ for the minimum and $r=p^m-1$ for the maximum. For $E>0$ and odd $p$, the first block all of whose entries satisfy $p^E\mid B(x)$ begins at $p^m(p^E+1)/2$. Kummer's theorem supplies the carry interpretation. Sakib gives the valuation distribution for a full block beginning at zero. [Sakib, Theorem 1](https://doi.org/10.33774/coe-2026-1w9zm)

The accompanying note gives a written formula for the number of failed binary tests below $2^b$ for every fixed window length. Lean verifies the binary residue conditions, the shifted support count and its Fibonacci identity. The historical notes credit the known single-factor count and the shifted Schreier set identities. [Binary window proof](BinaryWindowCount.md)

## Verification

The replay uses Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, and Python 3. Run `lake env python path/to/replay.py` from the pinned Mathlib checkout. It builds all seven modules in an empty directory, audits the printed theorem axioms and runs the independent arithmetic checks. The recorded results include 810 direct comparisons for binary windows and 1,008 for the unit-cofactor counter, including 810 against exact integer binomial coefficients. [Verification receipt](verification.json)

To count unit cofactors in the block with (p=5), (E=5), width 8 and prefix 12, run `python count_windows.py 5 5 8 12`. The result is 180,334 qualifying cofactors among 390,625 integers in the block.
