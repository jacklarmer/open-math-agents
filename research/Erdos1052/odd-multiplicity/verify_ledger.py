"""Replay the forced odd primes and the 3-adic budget for Erdos 1052.

Run with Python 3.9 or newer and assertion checking enabled. The finite
examples check the formulas. The accompanying proof supplies the general
bound for every odd exponent a.
"""
from math import prod


def factor(n):
    result = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        result[n] = 1
    return result


def forced_closure(e):
    # A source is 3^e+1 or p+1 for a simple prime p already forced.
    # Its odd factors >3 must occur in P, and have capacity one in 2n.
    sources = {}
    stack = [(3, 3**e + 1)]
    cost = 0
    while stack:
        parent, value = stack.pop()
        factors = factor(value)
        assert prod(p**k for p, k in factors.items()) == value
        cost += factors.get(3, 0)
        for p, k in factors.items():
            if p <= 3:
                continue
            assert k == 1 and p not in sources, "fixed closure already impossible"
            sources[p] = parent
            stack.append((p, p + 1))
    return sources, cost


def check_lifting(a):
    # For positive odd a, v3(2^a+1) = 1 + v3(a).
    x = 2**a + 1
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    assert v == 1 + factor(a).get(3, 0)

    # Adding prime multipliers one by one produces disjoint multiplicative
    # blocks in the factorization of 2^a+1 (indeed, the blocks telescope).
    b = 1
    blocks = []
    for p, k in factor(a).items():
        for _ in range(k):
            block, remainder = divmod(2**(b*p) + 1, 2**b + 1)
            assert remainder == 0 and block % 3 == p % 3
            blocks.append(block)
            b *= p
    assert b == a and 3 * prod(blocks) == 2**a + 1


if __name__ == "__main__":
    for e, expected in ((11, 7), (13, 8), (19, 13)):
        sources, cost = forced_closure(e)
        assert e - 1 - cost == expected
        print(f"e={e}: forced primes {sorted(sources)}, "
              f"fixed 3-adic cost {cost}, residual budget {expected}")
    for a in range(1, 1002, 2):
        check_lifting(a)
    print("Verified the geometric blocks and the lifting formula for all 501 odd a <= 1001.")
