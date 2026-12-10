"""Count p-coprime cofactors passing a central-binomial divisibility test in an aligned block.

The prefix valuation and the valuation of twice the prefix plus one determine the
three possible successor states for odd primes. BlockExtrema supplies both cutoffs.
"""

from functools import cache
from math import isqrt


def central_valuation(n, p):
    """Count the carries in n+n in base p (Kummer)."""
    count = carry = 0
    while n:
        n, digit = divmod(n, p)
        carry = int(2 * digit + carry >= p)
        count += carry
    return count


def valuation(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def count_window(p, exponent, width, prefix):
    """Number of units x in [prefix*p**width, (prefix+1)*p**width) with p**exponent | B(x)."""
    if p < 3 or p % 2 == 0 or any(p % j == 0 for j in range(3, isqrt(p) + 1, 2)):
        raise ValueError('p must be an odd prime')
    if min(exponent, width, prefix) < 0:
        raise ValueError('exponent, width and prefix must be nonnegative')
    t = p // 2

    @cache
    def descend(remaining, need, carry_chain):
        # Only called on positive-width intervals. Every such interval has this many units.
        if need <= 0:
            return (p - 1) * p ** (remaining - 1)
        if need > remaining + carry_chain:
            return 0
        if remaining == 1:
            # Only the t digits above the midpoint can meet a positive remaining need.
            return t
        # Digits below, equal to, and above the midpoint respectively.
        return (t * descend(remaining - 1, need, 0)
                + descend(remaining - 1, need, carry_chain + 1)
                + t * descend(remaining - 1, need - carry_chain - 1, 0))

    need = exponent - central_valuation(prefix, p)
    if width == 0:
        return int(prefix % p != 0 and need <= 0)
    return descend(width, need, valuation(2 * prefix + 1, p))


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('p', 'exponent', 'width', 'prefix'):
        parser.add_argument(arg, type=int)
    args = parser.parse_args()
    print(count_window(args.p, args.exponent, args.width, args.prefix))
