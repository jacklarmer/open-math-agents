"""Independently check the least-hypotenuse formula for p = 4q + 1."""

from collections import Counter
from math import isqrt, prod
from pathlib import Path
import argparse
import json


def sieve(limit):
    flags = bytearray(b'\x01') * (limit + 1)
    flags[:2] = b'\x00\x00'
    for divisor in range(2, isqrt(limit) + 1):
        if flags[divisor]:
            flags[divisor * divisor::divisor] = bytes((limit - divisor * divisor) // divisor + 1)
    return flags


def factors(n):
    result = []
    for d in range(2, isqrt(n) + 1):
        while n % d == 0:
            result.append(d)
            n //= d
        if n == 1:
            break
    if n > 1:
        result.append(n)
    return result


def triples_with_hypotenuse_at_most_ten():
    return [(a, b, c) for c in range(1, 11) for b in range(1, c) for a in range(1, b)
            if a * a + b * b == c * c]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--limit', type=int, default=1000000)
    cli.add_argument('--b-file', type=Path, help='Optional local copy of the OEIS b-file for A260946')
    options = cli.parse_args()
    flags = sieve(options.limit)
    values = {}
    if options.b_file:
        for line in options.b_file.read_text(encoding='utf8').splitlines():
            if line.strip() and not line.lstrip().startswith('#'):
                index, value = map(int, line.split())
                values[index] = value
    triangles = triples_with_hypotenuse_at_most_ten()
    assert triangles == [(3, 4, 5), (6, 8, 10)]
    obstruction = {n: factors(n*n+1) for n in (60, 480)}
    assert obstruction == {60: [13, 277], 480: [17, 13553]}
    counts = Counter()
    table_checks = 0
    largest = None
    for index, p in enumerate((p for p, prime in enumerate(flags) if prime), 1):
        if p <= 31 or (p - 1) % 4 or not flags[(p - 1) // 4]:
            continue
        q = (p - 1) // 4
        assert factors(p - 1) == [2, 2, q]
        witnesses = [t for t in triangles if pow(prod(t), (p-1)//2, p) != 1 and pow(prod(t), 4, p) != 1]
        assert len(witnesses) == 1
        least = witnesses[0][2]
        assert least == {29: 5, 53: 10, 77: 10}[p % 120]
        counts[p % 120] += 1
        if index in values:
            assert values[index] == least, (p, index, values[index], least)
            table_checks += 1
        largest = p
    print(json.dumps({'limit_inclusive': options.limit, 'eligible_primes': sum(counts.values()),
                      'largest_eligible_prime': largest, 'counts_by_residue_mod_120': dict(sorted(counts.items())),
                      'triples_with_hypotenuse_at_most_ten': triangles, 'square_plus_one_factors': obstruction,
                      'oeis_bfile_rows_compared': table_checks}, indent=2))


if __name__ == '__main__':
    main()
