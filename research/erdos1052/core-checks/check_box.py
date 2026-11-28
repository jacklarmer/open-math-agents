"""Check the fixed-core balance for every odd powerful c <= 10**6 and 5 <= a <= 60."""

from collections import Counter
from functools import cache
from itertools import combinations
import json
from math import gcd, isqrt, prod

from sympy import factorint, isprime


@cache
def factors(n):
    # All factorizations used by the box and controls lie below 2**64,
    # where SymPy's primality test is deterministic.
    assert 1 <= n < 2**64
    terms = tuple((int(p), int(v)) for p, v in factorint(n).items())
    assert prod(p**v for p, v in terms) == n
    assert all(isprime(p) and v > 0 for p, v in terms)
    return terms


def add_terms(debt, terms, sign=1):
    for p, multiplicity in terms:
        debt[p] += sign * multiplicity
        if debt[p] == 0:
            del debt[p]


def complete(debt, prohibited):
    # debt is the valuation vector for u/(2b), including contributions from
    # selected larger primes. The largest remaining odd valuation fixes the
    # next decision, since every odd prime divisor of q+1 is smaller than q.
    selected = []
    while True:
        p = max((p for p in debt if p > 2), default=None)
        if p is None:
            return tuple(sorted(selected)) if not debt else None
        if debt[p] != 1 or p in prohibited:
            return None
        del debt[p]
        selected.append(p)
        add_terms(debt, factors(p + 1))


@cache
def seed_debt(a):
    debt = Counter(dict(factors(2**a + 1)))
    debt[2] -= a + 1
    return debt


def candidate(a, c):
    debt = seed_debt(a).copy()
    c_factors = factors(c)
    for p, exponent in c_factors:
        add_terms(debt, factors(1 + p**exponent))
    add_terms(debt, c_factors, -1)
    selected = complete(debt, {p for p, _ in c_factors})
    if selected is not None:
        b = 2**a * c
        u = (2**a + 1) * prod(1 + p**v for p, v in c_factors)
        assert u * prod(p + 1 for p in selected) == 2 * b * prod(selected)
        assert all(3 <= p <= u and gcd(p, b) == 1 for p in selected)
    return selected


def controls():
    pool = [3, 5, 7, 11, 13, 17, 19, 23, 29]
    checked = 0
    for count in range(len(pool) + 1):
        for selected in combinations(pool, count):
            debt = Counter()
            for p in selected:
                add_terms(debt, ((p, 1),))
                add_terms(debt, factors(p + 1), -1)
            assert complete(debt.copy(), set()) == selected
            if selected:
                assert complete(debt, {selected[-1]}) is None
            checked += 1
    known = {(1, 1): 6, (2, 1): 60, (1, 9): 90, (6, 1): 87360,
             (18, 625): 146361946186458562560000}
    for (a, c), n in known.items():
        selected = candidate(a, c)
        assert selected is not None and 2**a * c * prod(selected) == n
    return checked


def powerful_cores(limit):
    # Every powerful positive integer has a unique x^2*y^3 representation
    # with squarefree y, by reducing each prime exponent modulo 2.
    cores = set()
    y = 1
    while y**3 <= limit:
        if all(v == 1 for _, v in factors(y)):
            for x in range(1, isqrt(limit // y**3) + 1, 2):
                c = x**2 * y**3
                assert c not in cores
                cores.add(c)
        y += 2
    assert all(c % 2 and all(v >= 2 for _, v in factors(c)) for c in cores)
    return sorted(cores)


def main():
    planted = controls()
    cores = powerful_cores(10**6)
    hits = []
    for c in cores:
        for a in range(5, 61):
            selected = candidate(a, c)
            if selected is None or len(selected) < 4:
                continue
            roots = [p for p in selected if (2**a + 1) % p == 0]
            hits.append(dict(a=a, c=c, primes=selected, roots=roots,
                             n=2**a * c * prod(selected)))
    print(json.dumps(dict(cores=len(cores), pairs=56 * len(cores),
                          planted_controls=planted, known_controls=5,
                          branch_completions=hits), indent=2))


if __name__ == "__main__":
    main()
