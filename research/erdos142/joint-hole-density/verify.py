"""Check the residue-descent enumeration, block bounds and density. Python 3.10+."""
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, lgamma, log, prod


def prime_powers(m):
    for p in range(2, m + 1):
        if any(p % d == 0 for d in range(2, p)):
            continue
        power = p
        while power * p <= m:
            power *= p
        yield p, power


@cache
def allowed_lists(m):
    """Construct all admissible x-residues by CRT over compatible permutations."""
    factors = list(prime_powers(m))
    period = prod(q for _, q in factors)
    maps = []
    crt = []
    for p, q in factors:
        moduli = []
        d = p
        while d < q:
            moduli.append(d)
            d *= p
        maps.append([f for f in permutations(range(q))
                     if all(((i - j) % d == 0) == ((f[i] - f[j]) % d == 0)
                            for i, j in combinations(range(q), 2) for d in moduli)])
        crt.append((period // q) * pow(period // q, -1, q))
    rows = tuple(tuple(sum(c * f[i % len(f)] for c, f in zip(crt, fs)) % period
                       for i in range(1, m + 1)) for fs in product(*maps))
    group_order = prod(factorial(p) ** ((q - 1) // (p - 1)) for p, q in factors)
    assert len(rows) == len(set(rows)) == group_order
    return period, rows


def descent_count(m, k, n):
    width = (m + 1) * k - n
    period, rows = allowed_lists(m)
    q, r = divmod(width, period)
    count = 0
    for row in rows:
        residues = [(i * k - x) % period for i, x in enumerate(row, 1)]
        descents = sum(x > y for x, y in zip(residues, residues[1:]))
        count += comb(q + m - descents - int(residues[-1] >= r), m)
    assert len(rows) * comb(q, m) <= count <= len(rows) * comb(q + m, m)
    return count


def direct_count(m, k, n):
    """Test every m-subset against the APs of the interval."""
    hits = [0] * n
    bit = 1
    for d in range(1, (n - 1) // (k - 1) + 1):
        for start in range(n - (k - 1) * d):
            for i in range(k):
                hits[start + i * d] |= bit
            bit <<= 1
    count = 0
    for subset in combinations(hits, m):
        covered = 0
        for item in subset:
            covered |= item
        count += covered == bit - 1
    return count


def log_density(m):
    """Log of B_m/L_m^m, without constructing the large integers."""
    sieve = bytearray(b"\x01") * (m + 1)
    for d in range(2, int(m ** 0.5) + 1):
        if sieve[d]:
            sieve[d*d::d] = bytes((m - d*d) // d + 1)
    total = 0.0
    for p in range(2, m + 1):
        if sieve[p]:
            q = p
            while q * p <= m:
                q *= p
            total += ((q - 1) // (p - 1)) * lgamma(p + 1) - m * log(q)
    return total


def main():
    cases, subsets = 0, 0
    for m, largest_k in [(2, 22), (3, 16), (4, 12), (5, 8)]:
        for k in range(m + 1, largest_k + 1):
            for n in range(m * k, (m + 1) * (k - 1) + 1):
                assert descent_count(m, k, n) == direct_count(m, k, n), (m, k, n)
                cases += 1
                subsets += comb(n, m)
    for m in range(2, 6):
        period, rows = allowed_lists(m)
        assert abs(log(len(rows)) - m * log(period) - log_density(m)) < 1e-10
        for k in [m * period, m * period + 1, m * m * period, 101 * m * period + 3]:
            assert descent_count(m, k, m * k) > 0
    print(f"Exact descent counts match {cases} cases and {subsets:,} subsets.")
    print("m     -log(B_m / L_m^m) / m^2")
    for m in (100, 1000, 10000, 100000, 1000000):
        print(f"{m:<7d} {-log_density(m)/m**2:.8f}")


if __name__ == "__main__":
    main()
