"""Check the A260946 H2 inequality by Berggren's tree and modular powers.

Usage: python independent.py [upper_prime_bound]
       python independent.py --primes 12437 55733
The first tested prime exceeds 500. Only the standard library is required.
"""

from bisect import bisect_left
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import sys


def prime_factors(n):
    primes = []
    for d in range(2, isqrt(n) + 1):
        if d * d > n:
            break
        if n % d == 0:
            primes.append(d)
            while n % d == 0:
                n //= d
    if n > 1:
        primes.append(n)
    return primes


def triangle_products(limit):
    """Generate each primitive triple with its odd leg first, then scale."""
    stack = [(3, 4, 5)]
    entries = []
    while stack:
        a, b, c = stack.pop()
        if c >= limit:
            continue
        volume = a * b * c
        for k in range(1, (limit - 1) // c + 1):
            entries.append((k * c, k**3 * volume))
        stack.extend([
            (a-2*b+2*c, 2*a-b+2*c, 2*a-2*b+3*c),
            (a+2*b+2*c, 2*a+b+2*c, 2*a+2*b+3*c),
            (-a+2*b+2*c, -2*a+b+2*c, -2*a+2*b+3*c),
        ])
    entries.sort()
    return list(zip(*entries))


def sweep(limit):
    hypotenuses, volumes = triangle_products(limit)
    counterexamples = []
    digest = sha256()
    tested_pairs = 0
    tested_primes = 0
    max_ratio = (0, 1, None)
    for p in range(501, limit + 1, 2):
        if prime_factors(p) != [p] or prime_factors(p // 2) == [p // 2]:
            continue
        factors = prime_factors(p - 1)
        threshold = 8 * len(factors) * (len(factors) + 1)
        large = [q for q in factors if q > threshold]
        if not large:
            continue
        tested_primes += 1
        total = bisect_left(hypotenuses, p)
        for q in large:
            tested_pairs += 1
            exponent = (p - 1) // q
            hits = sum(pow(v, exponent, p) == 1 for v in volumes[:total])
            num = q * hits
            digest.update(f'{p},{q},{total},{hits}\n'.encode('ascii'))
            if num > 2 * total:
                counterexamples.append(dict(p=p, q=q, exponent=exponent, total=total, hits=hits))
            if num * max_ratio[1] > total * max_ratio[0]:
                max_ratio = num, total, p
    return dict(limit=limit, checked_primes=tested_primes, checked_pairs=tested_pairs,
                counts_sha256=digest.hexdigest(), counterexamples=counterexamples,
                greatest_ratio=dict(p=max_ratio[2], numerator=max_ratio[0], denominator=max_ratio[1]))


def selected_cases(primes):
    hypotenuses, volumes = triangle_products(max(primes))
    rows = []
    for p in primes:
        assert prime_factors(p) == [p] and prime_factors(p // 2) != [p // 2] and p > 500
        factors = prime_factors(p - 1)
        threshold = 8 * len(factors) * (len(factors) + 1)
        total = bisect_left(hypotenuses, p)
        for q in factors:
            if q > threshold:
                exponent = (p - 1) // q
                selected = [v for v in volumes[:total] if pow(v, exponent, p) == 1]
                hits = len(selected)
                small_primes = [r for r in factors if r <= threshold]
                surviving = sum(all(pow(v, (p - 1) // r, p) != 1 for r in small_primes)
                                for v in selected)
                rows.append(dict(p=p, q=q, exponent=exponent, total=total, hits=hits,
                                 lhs=q*hits, rhs=2*total, small_primes=small_primes,
                                 small_survivor_hits=surviving, small_survivor_lhs=q*surviving))
    return rows


if __name__ == '__main__':
    if sys.argv[1:2] == ['--primes']:
        result = selected_cases(list(map(int, sys.argv[2:])))
        name = 'independent-candidates.json'
    else:
        limit = int(sys.argv[1]) if len(sys.argv) == 2 else 50000
        if limit < 501:
            raise SystemExit('The upper limit must be at least 501.')
        result = sweep(limit)
        name = f'independent-{limit}.json'
    output = json.dumps(result, indent=2) + '\n'
    Path(__file__).with_name(name).write_text(output, encoding='utf-8')
    print(output, end='')
