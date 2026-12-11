"""Enumerate normalized Pythagorean triples using Euclid's parametrization."""

from math import gcd


def enumerate_triples(p):
    m = 2
    while m * m + 1 < p:
        for n in range(1, m):
            hypotenuse = m * m + n * n
            if hypotenuse >= p:
                break
            if (m - n) % 2 == 0 or gcd(m, n) != 1:
                continue
            short, long = sorted((m * m - n * n, 2 * m * n))
            for scale in range(1, (p - 1) // hypotenuse + 1):
                yield short * scale, long * scale, hypotenuse * scale
        m += 1


def selected(triple, p, q):
    a, b, c = triple
    return pow(a * b * c, (p - 1) // q, p) == 1
