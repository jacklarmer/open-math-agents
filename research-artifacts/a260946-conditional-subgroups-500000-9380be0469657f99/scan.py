"""Exhaust the registered H2 at primes through an integer bound (requires NumPy)."""

import argparse
from bisect import bisect_left
from collections import Counter
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path

import numpy as np


def least_factors(limit):
    table = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if table[p] == p:
            for n in range(p * p, limit + 1, p):
                if table[n] == n:
                    table[n] = p
    return table


def distinct_factors(n, table):
    factors = []
    while n > 1:
        p = table[n]
        factors.append(p)
        while n % p == 0:
            n //= p
    return factors


def triangle_products(bound):
    rows = []
    for m in range(2, isqrt(bound - 2) + 1):
        for n in range(1 + m % 2, m, 2):
            c = m * m + n * n
            if c >= bound:
                break
            if gcd(m, n) != 1:
                continue
            prod = (m * m - n * n) * (2 * m * n) * c
            for k in range(1, (bound - 1) // c + 1):
                rows.append((k*c, prod*k**3))
    rows.sort()
    hypotenuses = [c for c, _ in rows]
    products = np.array([prod for _, prod in rows], dtype=np.int64)
    return hypotenuses, products


def primitive_root(p, factors):
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in factors):
            return g
    raise AssertionError(f'No primitive root of {p}')


def subgroup(p, q, g):
    values = np.zeros(p, dtype=np.bool_)
    step = pow(g, q, p)
    t = 1
    for _ in range((p - 1) // q):
        values[t] = True
        t = t * step % p
    assert t == 1 and values.sum() == (p - 1) // q
    return values


def scan(bound):
    if bound**3 > np.iinfo(np.int64).max:
        raise ValueError('Bound would make 64-bit triangle products unsafe')
    table = least_factors(bound)
    hypotenuses, products = triangle_products(bound)
    counts = Counter()
    ledger = sha256()
    counterexamples = []
    for p in range(501, bound + 1, 2):
        if table[p] != p:
            continue
        counts['primes'] += 1
        if table[p // 2] == p // 2:
            continue
        counts['nonsafe_primes'] += 1
        factors = distinct_factors(p - 1, table)
        s = len(factors)
        qs = [q for q in factors if 8*s*(s+1) < q]
        if not qs:
            continue
        counts['primes_with_eligible_q'] += 1
        total = bisect_left(hypotenuses, p)
        residues = products[:total] % p
        g = primitive_root(p, factors)
        for q in qs:
            counts['eligible_pairs'] += 1
            hits = int(subgroup(p, q, g)[residues].sum())
            ledger.update(f'{p},{q},{total},{hits}\n'.encode('ascii'))
            if q*hits > 2*total:
                row = {'p':p,'q':q,'exponent':(p-1)//q,'total':total,'hits':hits,
                       'excess':q*hits-2*total}
                counterexamples.append(row)
    return {'lower_exclusive':500,'upper_inclusive':bound,'counts':dict(counts),
            'pair_rows_sha256':ledger.hexdigest(),
            'counterexamples':counterexamples}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = json.dumps(scan(args.bound), indent=2) + '\n'
    if args.output:
        args.output.write_text(result, encoding='utf-8')
    print(result, end='')
