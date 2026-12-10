"""Check binary failure counts using endpoint digits, direct valuations, and Schreier sets."""

from math import comb, prod


def fibonacci(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def binomial(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def split_counts(m, b):
    h = (m - 1).bit_length()
    width = b - h
    assert m >= 1 and width >= 0
    period = 1 << h
    direct_rows = 0
    schreier_rows = 0
    for a in range(period):
        if a >= m:
            threshold = m + (a - m).bit_count() - 2 * a.bit_count()
            count = sum(binomial(width, w) for w in range(threshold))
            direct_rows += count
            schreier_rows += count
            continue
        shift = m + (period + a - m).bit_count() - 2 * a.bit_count() - 1
        direct_rows += sum(
            binomial(width - max(0, w - shift + 1), w) for w in range(1, width + 1)
        )
        upper = width + shift - 2
        if upper > 0:
            with_small_minimum = sum(
                binomial(upper - j, i)
                for j in range(1, min(shift - 2, upper) + 1)
                for i in range(j)
            )
            schreier_rows += fibonacci(upper + 2) - 1 - with_small_minimum
    assert direct_rows == schreier_rows
    return direct_rows


def valuation_two(n):
    assert n > 0
    return (n & -n).bit_length() - 1


if __name__ == "__main__":
    for b in range(1, 10):
        for m in range(1, min(40, 2**b) + 1):
            direct = 0
            for n in range(m, 2**b):
                falling = prod(range(n - m + 1, n + 1))
                direct += valuation_two(falling) > valuation_two(comb(2 * n, n))
            assert split_counts(m, b) == direct
    for b in (30, 64, 100):
        failed = split_counts(19, b)
        core = 2995 * fibonacci(b) + 4846 * fibonacci(b + 1)
        print(f"m=19 b={b} failed={failed} correction={failed - core}")
