"""Check reflection and orbit counts for minimum arithmetic-progression hitting sets.

Run with Python 3.9+ (standard library). Independent tests include direct
incidence with every AP and explicit enumeration of orbits of actual subsets.
"""
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, prod


def prime_powers(m):
    for p in range(2, m + 1):
        if any(p % d == 0 for d in range(2, p)):
            continue
        q = p
        while q * p <= m:
            q *= p
        yield p, q


@cache
def tree_maps(p, q):
    """Leaf permutations preserving congruences at every level, low digit first."""
    if q == 1:
        return ((0,),)
    branches = tree_maps(p, q // p)
    return tuple(tuple(sigma[x % p] + p * child[x % p][x // p] for x in range(q))
                 for sigma in permutations(range(p))
                 for child in product(branches, repeat=p))


def tree_order(p, q):
    return factorial(p) ** ((q - 1) // (p - 1))


def centralizer_order(p, q):
    if p == 2:
        return 2 ** (q // 2)
    half = (p - 1) // 2
    result, prev = 1, 1
    while prev < q:
        result *= 2 ** half * factorial(half) * tree_order(p, prev) ** half
        prev *= p
    return result


def intertwines(row, a, b):
    q = len(row)
    return all(row[(a - x) % q] == (b - y) % q for x, y in enumerate(row))


def check_local_groups():
    for p, q in [(2, 2), (2, 4), (2, 8), (2, 16), (3, 3), (3, 9), (5, 5), (7, 7)]:
        group = tree_maps(p, q)
        order = tree_order(p, q)
        size = centralizer_order(p, q)
        assert len(set(group)) == order
        if q <= 7:
            divisors = [p ** j for j in range(1, q) if p ** j < q]
            by_congruences = {f for f in permutations(range(q)) if all(
                ((u - v) % d == 0) == ((f[u] - f[v]) % d == 0)
                for u, v in combinations(range(q), 2) for d in divisors)}
            assert set(group) == by_congruences
        for a, b in [(0, 0), (1, 1), (0, 1), (1, 0), (2, 4)]:
            selected = [f for f in group if intertwines(f, a, b)]
            assert len(selected) == (0 if p == 2 and (a - b) % 2 else size)
            if a % 2 == 0 and b % 2 == 0:
                mid = sum(f[(a // 2) % q] == (b // 2) % q for f in selected)
                assert mid * (2 if p == 2 else 1) == size
        if p == 2:
            assert size ** 2 == 2 * order
        else:
            e, t = 0, q
            while t > 1:
                t //= p
                e += 1
            half = (p - 1) // 2
            assert size ** 2 * factorial(p) ** e == order * (2 ** half * factorial(half)) ** (2 * e)


@cache
def residue_rows(m, n_residue=None):
    """Full x-residues, or their admissible first half when reflected."""
    factors = list(prime_powers(m))
    period = prod(q for _, q in factors)
    half = m // 2
    if n_residue is not None and (m - n_residue) % 2:
        return ()
    local, crt = [], []
    for p, q in factors:
        row_group = tree_maps(p, q)
        if n_residue is not None:
            row_group = [f for f in row_group if intertwines(f, m + 1, n_residue + 1)]
            if m % 2:
                row_group = [f for f in row_group if f[((m + 1) // 2) % q] == ((n_residue + 1) // 2) % q]
        local.append(row_group)
        crt.append((period // q) * pow(period // q, -1, q))
    length = m if n_residue is None else half
    rows = tuple(tuple(sum(c * f[i % len(f)] for c, f in zip(crt, maps)) % period
                       for i in range(1, length + 1)) for maps in product(*local))
    if n_residue is None:
        expected = prod(tree_order(p, q) for p, q in factors)
    else:
        expected = prod(centralizer_order(p, q) for p, q in factors) // (2 if m % 2 else 1)
    assert len(rows) == len(set(rows)) == expected
    return rows


def formula(m, k, n, reflected):
    period = prod(q for _, q in prime_powers(m))
    s = (m + 1) * k - n
    width = (s + 1) // 2 if reflected else s
    blocks, tail = divmod(width, period)
    rows = residue_rows(m, n % (2 * period) if reflected else None)
    total = 0
    for row in rows:
        residues = [(i * k - x) % period for i, x in enumerate(row, 1)]
        descents = sum(a > b for a, b in zip(residues, residues[1:]))
        h = len(row)
        total += comb(blocks + h - descents - int(residues[-1] >= tail), h)
    return total


def incidence(k, n):
    """At each of the n points, record every AP containing that point."""
    mask = [0] * n
    bit = 1
    for d in range(1, (n - 1) // (k - 1) + 1):
        for start in range(n - (k - 1) * d):
            for x in range(start, start + k * d, d):
                mask[x] |= bit
            bit <<= 1
    return mask, bit - 1


def direct_symmetric(m, n, mask, full):
    if m % 2 and n % 2 == 0:
        return 0, 0
    initial = mask[n // 2] if m % 2 else 0
    pairs = [mask[i] | mask[n - 1 - i] for i in range(n // 2)]
    hits = 0
    for subset in combinations(pairs, m // 2):
        covered = initial
        for pair in subset:
            covered |= pair
        hits += covered == full
    return hits, comb(n // 2, m // 2)


def direct_orbits(m, n, mask, full):
    hist = set()
    total = 0
    for subset in combinations(range(n), m):
        covered = 0
        for x in subset:
            covered |= mask[x]
        if covered == full:
            total += 1
            reflected = tuple(n - 1 - x for x in reversed(subset))
            hist.add(min(subset, reflected))
    return total, len(hist)


def test_positivity(m, k, n, count, mask, full):
    period = prod(q for _, q in prime_powers(m))
    j = next(j for j in range(period) if gcd(k - j, period) == 1)
    slack = (m + 1) * k - n - 1 - (m - 1) * j
    feasible = (m - n) % 2 == 0 and slack >= 0
    assert bool(count) == feasible, (m, k, n, count, j)
    if feasible:
        assert slack % 2 == 0
        witness = [i * k - slack // 2 - (i - 1) * j - 1 for i in range(1, m + 1)]
        assert witness == [n - 1 - x for x in reversed(witness)]
        covered = 0
        for x in witness:
            assert 0 <= x < n
            covered |= mask[x]
        assert covered == full


def main():
    check_local_groups()
    cases = sym_sets = total_sets = orbit_cases = 0
    for m, largest_k in [(2, 29), (3, 24), (4, 19), (5, 16), (6, 12)]:
        for k in range(m + 1, largest_k + 1):
            for n in range(m * k, (m + 1) * (k - 1) + 1):
                mask, full = incidence(k, n)
                fixed, tested = direct_symmetric(m, n, mask, full)
                assert fixed == formula(m, k, n, True), (m, k, n)
                test_positivity(m, k, n, fixed, mask, full)
                sym_sets += tested
                cases += 1
                if comb(n, m) <= 100_000:
                    ordinary, orbits = direct_orbits(m, n, mask, full)
                    counted = formula(m, k, n, False)
                    assert ordinary == counted and 2 * orbits == counted + fixed
                    total_sets += comb(n, m)
                    orbit_cases += 1
    # Widths exceeding the CRT period test genuinely multiblock lifts too.
    for m, k in [(2, 31), (3, 41), (4, 71), (5, 131), (6, 131)]:
        for h in [0, 1]:
            n = m * k + h
            mask, full = incidence(k, n)
            fixed, tested = direct_symmetric(m, n, mask, full)
            assert fixed == formula(m, k, n, True)
            test_positivity(m, k, n, fixed, mask, full)
            sym_sets += tested
            cases += 1
    print(f"Reflected counts and existence: {cases:,} triples, {sym_sets:,} symmetric subsets tested.")
    print(f"Ordinary and orbit counts: {orbit_cases:,} triples, {total_sets:,} unrestricted subsets tested.")
    print("Prime-power groups checked at q=2,4,8,16,3,9,5,7.")
    print("m   k    N   all  fixed  orbits")
    for m in range(2, 7):
        k = 7 if m <= 4 else 11
        n = m * k
        fixed, all_hits = formula(m, k, n, True), formula(m, k, n, False)
        print(f"{m}  {k:2}  {n:3}  {all_hits:4}  {fixed:5}  {(fixed + all_hits) // 2:6}")


if __name__ == "__main__":
    main()
