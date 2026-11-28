"""Check the formula against every hole set in a finite test grid. Python 3.9+."""

from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, lcm, prod


def prime_powers(m):
    result = []
    for p in range(2, m + 1):
        if any(p % divisor == 0 for divisor in range(2, p)):
            continue
        q = p
        while p * q <= m:
            q *= p
        result.append((p, q))
    return result


def local_maps(p, q):
    """Residue images with the image of index 1 normalized to zero."""
    moduli = []
    modulus = p
    while modulus < q:
        moduli.append(modulus)
        modulus *= p
    for perm in permutations(range(q)):
        if perm[1] != 0:
            continue
        if all(((i - j) % d == 0) == ((perm[i] - perm[j]) % d == 0)
               for i, j in combinations(range(q), 2) for d in moduli):
            yield perm


@lru_cache(None)
def pattern_data(m):
    factors = prime_powers(m)
    period = prod(q for _, q in factors)
    coefficients = [(period // q) * pow(period // q, -1, q) for _, q in factors]
    maps = [tuple(local_maps(p, q)) for p, q in factors]
    patterns = set()
    for components in product(*maps):
        image = [
            sum(c * mapping[i % len(mapping)]
                for c, mapping in zip(coefficients, components)) % period
            for i in range(1, m + 1)
        ]
        assert image[0] == 0
        gaps = tuple((b - a) % period for a, b in zip(image, image[1:]))
        assert gaps not in patterns
        patterns.add(gaps)
    group_size = prod(factorial(p) ** ((q - 1) // (p - 1)) for p, q in factors)
    assert len(patterns) * period == group_size
    return period, patterns


def formula(m, k, n):
    assert k > m >= 2 and m * k <= n <= (m + 1) * (k - 1)
    width = (m + 1) * k - n
    period, patterns = pattern_data(m)
    total = 0
    for gaps in patterns:
        residual = width - sum((k - gap) % period for gap in gaps)
        last = (residual - 1) // period
        if last >= 0:
            total += residual * comb(last + m - 1, m - 1)
            total -= period * (m - 1) * comb(last + m - 1, m)
    return total


def direct(m, k, n):
    """Build every progression and test each m-subset without congruence filters."""
    incident = [0] * n
    bit = 1
    for step in range(1, (n - 1) // (k - 1) + 1):
        for first in range(n - (k - 1) * step):
            for position in range(first, first + k * step, step):
                incident[position] |= bit
            bit <<= 1
    target = bit - 1
    hits = 0
    for selection in combinations(incident, m):
        covered = 0
        for mask in selection:
            covered |= mask
        hits += covered == target
    return hits


def verify():
    cases = subsets = 0
    for m, first_k, last_k in [(2, 3, 17), (3, 4, 12), (4, 5, 10), (5, 6, 8)]:
        period = lcm(*range(1, m + 1))
        for k in range(first_k, last_k + 1):
            deficit = next(j for j in range(k) if gcd(k - j, period) == 1)
            for n in range(m * k, (m + 1) * (k - 1) + 1):
                observed, expected = direct(m, k, n), formula(m, k, n)
                assert observed == expected, (m, k, n, observed, expected)
                assert (observed > 0) == ((m + 1) * k - n > (m - 1) * deficit)
                cases += 1
                subsets += comb(n, m)
    period, patterns = pattern_data(4)
    assert period == 12 and patterns == {(u, u, u) for u in (1, 5, 7, 11)}
    period, patterns = pattern_data(5)
    affine = {(u,) * 4 for u in range(period) if gcd(u, period) == 1}
    assert len(patterns) == 96 and affine <= patterns and len(patterns - affine) == 80
    print(f"Verified {cases} parameter triples and {subsets:,} hole sets.")
    print("Four-hole patterns: 4. Five-hole patterns: 96, including 80 nonaffine.")
    print("C4(k,4k), k=5..10:", [formula(4, k, 4*k) for k in range(5, 11)])


if __name__ == "__main__":
    verify()
