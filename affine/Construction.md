# An affine labeling of a four-cycle and repeated odd directed cycles

For each integer \(a\ge0\), there is a graceful difference labeling of one directed four-cycle, two directed five-cycles, and, for each \(0\le i<a\), two cycles of length \(9\cdot19^i\) and four cycles of length \(45\cdot19^i\). Thus the number of odd circuits is \(2+6a\). For \(a=1\) the graph has 212 vertices. All differences below are signed integers in the sense of Hertz and Picouleau. [Problem statement and original paper](https://arxiv.org/abs/1908.11300)

## The labeling

Let \(m=11\cdot19^a=9t+2\), so \(t\) is positive and odd. On the residues \(0,\ldots,m-1\), start with the permutation \(x\mapsto -2x-2\pmod m\) using least nonnegative representatives. Its fixed point is \(h=3t\). Keep every other orbit. Replace the fixed point with the cyclic order

\[
 (h,\ m+2,\ m,\ m+1).
\]

Label each vertex with its own integer. This uses precisely \(0,\ldots,m+2\). To get the conventional labels from 1, add one everywhere.

The old differences are distinct even modulo \(m\), since a difference at \(x\) is congruent to \(-3x-2\), and \(3\) is invertible modulo \(m\). The new differences in cyclic order are \(6t+4,-2,1,-6t-3\). For an old arc of signed difference \(d\), its unique possible starting label solves \(3x\equiv-2-d\pmod m\), and its ending label \(x+d\) must lie in \([0,m-1]\). Each candidate fails this interval test.

| New difference \(d\) | Only possible old start \(x\) | Required old end \(x+d\) |
|---|---|---|
| \(6t+4\) | \(7t\) | \(13t+4\) |
| \(-2\) | \(0\) | \(-2\) |
| \(1\) | \(m-1\) | \(m\) |
| \(-6t-3\) | \(5t+1\) | \(-t-2\) |

This argument works for every odd \(m\equiv2\pmod9\) with \(m\ge11\). The Lean source proves that the labeling is a permutation and that its signed differences are injective for the entire range.

## The orbit lengths

Translating the fixed point to zero turns the old permutation into multiplication by \(-2\). By the Chinese remainder theorem, use the coordinates modulo 11 and modulo \(19^a\). In the first coordinate every nonzero element has orbit length 5, since \((-2)^5=-32\equiv1\pmod{11}\) and 5 is prime. In the second coordinate an element of additive order \(19^j\), \(j\ge1\), has orbit length \(9\cdot19^{j-1}\). Indeed the order of \(-2\) modulo 19 is 9, since \((-2)^3\not\equiv1\) and \((-2)^9-1=-513=-27\cdot19\). Raising to the nineteenth power increases the 19-adic valuation of \(u-1\) by exactly one whenever \(19\mid u-1\), by the binomial expansion. Raising to a power coprime to 19 leaves that valuation unchanged.

With second coordinate zero we get two five-cycles. For each \(j=1,\ldots,a\), the second coordinate has \(18\cdot19^{j-1}\) elements of additive order \(19^j\). Pairing them with first coordinate zero gives two cycles of length \(9\cdot19^{j-1}\). Pairing them with the ten nonzero first coordinates gives four cycles of length \(45\cdot19^{j-1}\), because their two orbit lengths are coprime. The one fixed point has already been replaced by the four-cycle.

The orbit count is a written proof. The accompanying checker independently reconstructs every orbit and every signed arc difference in the displayed family for the tested exponents. The general registered question permits arbitrary lists of odd lengths.

## Reproduction

From an extracted source archive run `python check_family.py` to verify the five example graphs. To replay the universal permutation and signed-difference theorem, use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From a checkout with that Mathlib available, run `lake env lean --root=/path/to/sources /path/to/sources/AffineCircuit.lean`. The theorem `AffineCircuit.graceful` should report the axioms `propext`, `Classical.choice` and `Quot.sound`.
