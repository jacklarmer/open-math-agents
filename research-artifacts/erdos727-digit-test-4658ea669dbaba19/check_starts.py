"""Check squared factorial windows by digit sums and report a prime for the first failure."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from math import factorial, isqrt
from pathlib import Path

here = Path(__file__).resolve().parent


def primes_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit - p*p)//p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def prime_factors(value, primes):
    factors = set()
    for p in primes:
        if p*p > value:
            break
        if value % p == 0:
            factors.add(p)
            while value % p == 0:
                value //= p
    if value > 1:
        factors.add(value)
    return factors


def weight(value, base):
    if base == 2:
        return value.bit_count()
    total = 0
    while value:
        value, rem = divmod(value, base)
        total += rem
    return total


def obstructions(n, k, factors):
    primes = set().union(*(factors(n+i) for i in range(1, k+1)))
    return [p for p in sorted(primes) if 2*k + weight(2*n, p) > 2*weight(n+k, p)]


def audit(table):
    raw = table.read_bytes()
    rows = [tuple(map(int, line.split()[1:])) for line in raw.decode().splitlines() if line.startswith("w ")]
    primes = primes_to(isqrt(max(n+k+1 for n,k in rows)))

    @cache
    def factors(n):
        return prime_factors(n, primes)

    for n in range(201):
        for k in range(12):
            direct = factorial(2*n) % factorial(n+k)**2 == 0
            assert direct == (not obstructions(n, k, factors))
    first_failed = {}
    for n, k in rows:
        assert not obstructions(n, k, factors), (n, k)
        misses = obstructions(n, k+1, factors)
        assert misses, (n, k+1)
        if k == 8:
            first_failed[n] = misses
    return {"tableSHA256":sha256(raw).hexdigest(), "individualStarts":len(rows),
            "recordedMaximumWidth":dict(sorted(Counter(k for _,k in rows).items())),
            "directFactorialChecks":201*12, "widthNineFailingPrimes":first_failed}


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    result = audit(parser.parse_args().table)
    print(json.dumps(result, indent=2))
    (here / "arithmetic.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
