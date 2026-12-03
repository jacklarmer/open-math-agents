"""Check concrete fibers of n/tau(n) using only integer arithmetic."""

from collections import Counter
from itertools import product
from math import gcd, isqrt, prod


def factor(n):
    exponents = Counter()
    divisor = 2
    while divisor <= isqrt(n):
        while n % divisor == 0:
            exponents[divisor] += 1
            n //= divisor
        divisor += 1
    if n > 1:
        exponents[n] += 1
    return exponents


def value(exponents):
    return prod(p**a for p, a in exponents.items())


def tau(exponents):
    return prod(a + 1 for a in exponents.values())


def complete_fiber(exponents):
    bound = isqrt(64 * tau(exponents) ** 3)
    return [t for t in range(1, bound + 1) if tau(exponents + factor(t)) == t]


def verify(pairs):
    exponents = Counter()
    primes = {p for pair in pairs for p in pair}
    assert len(primes) == 2 * len(pairs)
    assert all(factor(p) == {p: 1} and p > 2 for p in primes)
    D = 1
    for p, q in pairs:
        assert p < q and gcd(p - 1, q - 1) == q - p
        b = (q - 1) // (q - p)
        a = q * (b - 1)
        assert b >= 2 and a + 1 == p * b
        exponents[p] = a - 1
        exponents[q] = b - 2
        D *= b * (b - 1)

    normalization_primes = set(factor(2 * D))
    assert normalization_primes.isdisjoint(primes)
    h = len(normalization_primes)
    v = max(factor(D).values())
    e = 1
    while 2**e - 1 < v + e * h:
        e += 1
    S_factors = Counter({p: 2**e - 1 for p in normalization_primes})
    assert value(S_factors) % (D * tau(S_factors)) == 0
    c = value(exponents) * (value(S_factors) // (D * tau(S_factors)))

    selectors = set()
    for selection in product(*pairs):
        u = prod(selection)
        selectors.add(u)
        n_factors = S_factors + exponents + Counter(selection)
        assert value(n_factors) == c * tau(n_factors)
    assert len(selectors) == 2 ** len(pairs)
    return c, len(selectors)


if __name__ == '__main__':
    # The two explicitly checked integers are 1944 and 3240.
    c, count = verify([(3, 5)])
    assert c == 81 and all(n == c * tau(factor(n)) for n in (1944, 3240))
    print(f'F({c}) >= {count}')

    # Distinct twin-prime pairs in one dyadic interval suffice for this example.
    pairs = [(101, 103), (107, 109), (137, 139), (149, 151),
             (179, 181), (191, 193), (197, 199)]
    c, count = verify(pairs)
    print(f'F(c) >= {count}; c has {c.bit_length()} bits; '
          f'all {count} distinct quotient identities verified')

    # Here p=7, q=13 and B=2. Check every possible t in each finite fiber.
    for E in (1, 2, 3, 4):
        upper = complete_fiber(Counter({7: 12, 13: E - 1}))
        left = [7 * 2 * E * w for w in complete_fiber(factor(2 * E))]
        right = [13 * (E + 1) * w for w in complete_fiber(factor(E + 1))]
        assert upper == sorted(left + right)
        print(f'E={E}: exact t values {upper}')
