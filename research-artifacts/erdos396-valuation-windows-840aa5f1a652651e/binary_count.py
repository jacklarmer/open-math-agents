"""Count deficient binary valuations for the falling-factorial window."""
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def fibonacci(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def wrapped(length, shift):
    """Trailing-zero classes counted by their Fibonacci diagonal."""
    if length + shift + 1 < 0:
        return 0
    corrections = sum(choose(length, j + 1) - choose(length + shift - j, j + 1)
                      for j in range(shift + 1))
    return fibonacci(length + shift + 2) - 1 + corrections


def dyadic_count(m, b):
    if m < 1 or b < 0:
        raise ValueError('positive window length and nonnegative bit width required')
    e = (m - 1).bit_length()
    if b < e:
        return 0
    d, length = 1 << e, b - e
    total = 0
    for r in range(d):
        if r < m:
            shift = m - 3 - 2 * r.bit_count() + (d + r - m).bit_count()
            total += wrapped(length, shift)
        else:
            cutoff = m - 2 * r.bit_count() + (r - m).bit_count()
            total += sum(choose(length, j) for j in range(cutoff))
    return total


def direct_counts(m, largest_b):
    """Independently sum valuations of consecutive factors with a rolling window."""
    endpoints = {1 << b: b for b in range(largest_b + 1)}
    counts = [0] * (largest_b + 1)
    demand = total = 0
    for n in range(1, (1 << largest_b) + 1):
        if n in endpoints:
            counts[endpoints[n]] = total
        demand += (n & -n).bit_length() - 1
        if n > m:
            old = n - m
            demand -= (old & -old).bit_length() - 1
        if n >= m and n.bit_count() < demand:
            total += 1
    return counts


if __name__ == '__main__':
    for m in range(1, 46):
        direct = direct_counts(m, 17)
        assert direct == [dyadic_count(m, b) for b in range(18)], (m, direct)
    print('810 direct comparisons passed, 1 <= m <= 45 and 0 <= b <= 17')
    for b in (20, 30, 40, 64, 100, 200):
        print('m=19', 'b=', b, 'count=', dyadic_count(19, b))
