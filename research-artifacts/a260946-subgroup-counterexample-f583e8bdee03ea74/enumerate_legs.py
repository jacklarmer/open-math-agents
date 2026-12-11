"""Enumerate integer leg pairs and test by an exact integer square root."""

from math import isqrt


def enumerate_triples(p):
    for a in range(1, p):
        last_b = isqrt((p - 1) ** 2 - a * a)
        for b in range(a + 1, last_b + 1):
            square = a * a + b * b
            c = isqrt(square)
            if c * c == square:
                yield a, b, c


def selected(triple, p):
    a, b, c = triple
    product = (a * (b * c % p)) % p
    squared = product * product % p
    return squared * squared % p == 1
