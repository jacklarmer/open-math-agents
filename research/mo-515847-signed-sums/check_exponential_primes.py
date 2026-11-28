"""Verify the finite data and invariant bounds for the 9/5 prime sequence."""
from fractions import Fraction
from math import isqrt


def is_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def next_prime(x):
    n = x.numerator // x.denominator + 1
    while not is_prime(n):
        n += 1
    return n


r = Fraction(9, 5)
lo, hi, u = Fraction(7, 5), Fraction(8, 5), Fraction(11, 10)
primes = [next_prime(r**n) for n in range(1, 23)]
assert primes[:3] == [2, 5, 7]
assert primes[3:-1] == [11, 19, 37, 67, 113, 199, 359, 643, 1163, 2083,
                        3761, 6761, 12149, 21863, 39359, 70841, 127487, 229469]
assert all(r**n < p <= u*r**n for n, p in enumerate(primes[3:], 4))
assert r**22 > 396738
assert (r**5-r)/(r-1) >= u*r**5 and 1/(r-1) > u
assert sum(primes[:3]) < lo*r**4
assert lo + u < lo*r and lo*r**4 <= 15 <= hi*r**4
assert 1 + lo/r**2 > lo and u + hi/r**2 < hi
assert hi < r

reachable = 1
prefix_total = 0
missing = 15
samples = []
for n, p in enumerate(primes, 1):
    reachable |= reachable << p
    prefix_total += p
    max_discrepancy = 2 if n % 2 else 3
    assert any((reachable >> ((prefix_total - d) // 2)) & 1
               for d in range(prefix_total % 2, max_discrepancy + 1, 2))
    if n >= 4 and n % 2 == 0:
        if n > 4:
            missing += p
        assert not (reachable >> missing) & 1
        assert lo*r**n <= missing <= hi*r**n
        samples.append(missing)
assert samples[:4] == [15, 52, 165, 524]
print("Finite prime data, induction bounds, signed minima bounds and missing integers verified.")
print("First ten missing integers from the recurrence:", *samples[:10])
