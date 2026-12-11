"""Check the progression identities independently with exact central binomials and factorials."""
from math import comb, factorial


def valuation(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def check():
    rays = 0
    for p in (2, 3, 5, 7, 11):
        for m in range(1, 65):
            v = valuation(comb(2*m, m), p)
            if p == 2:
                assert v == m.bit_count()
            n = m
            while n <= 1000:
                assert valuation(comb(2*n, n), p) == v
                rays += 1
                n *= p
    windows = 0
    for n in range(1, 161):
        for k in range(1, 9):
            if factorial(2*n) % factorial(n+k)**2:
                continue
            windows += 1
            for p in (2, 3, 5, 7, 11):
                m = n // p**valuation(n,p)
                b = valuation(factorial(k),p)
                assert comb(2*m,m) % p**(2*b) == 0
                if p == 2:
                    assert m.bit_count() >= 2*b and m+1 >= 2**(2*b)
    return {"primePowerIndices": rays, "qualifyingSmallWindows": windows}


if __name__ == "__main__":
    print(check())
