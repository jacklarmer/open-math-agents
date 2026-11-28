"""Exact integer checks for the block construction in MathOverflow 515847."""

from fractions import Fraction


def minimum_signed(bits, total):
    """The integer bits encodes all attainable nonnegative subset sums."""
    half = total // 2
    largest = (bits & ((1 << (half + 1)) - 1)).bit_length() - 1
    return total - 2 * largest


def check(h, blocks):
    terms = [h + 1, 2 * h + 1]
    bits, total = 1, 0
    for a in terms:
        bits |= bits << a
        total += a
    assert minimum_signed(bits, total) == h
    q = 4 * h + 5
    for _ in range(blocks):
        u, v = (q - 1) // 2, (q + 1) // 2
        assert terms[-1] < u < v < q and v - u == 1 and u + v == q
        assert total == q - (h + 3)
        signed_block = {s*u + t*v + z*q for s in (-1, 1) for t in (-1, 1) for z in (-1, 1)}
        assert min(abs(z) for z in signed_block if z) - total == h + 2
        for a, ratio in zip((u, v, q), (
            Fraction(q - 1, 2 * (q - h - 3)),
            Fraction(q + 1, 3 * q - 2 * h - 7),
            Fraction(q, 2 * q - h - 3),
        )):
            assert Fraction(a, total) == ratio
            bits |= bits << a
            total += a
            terms.append(a)
        assert minimum_signed(bits, total) == h
        q *= 3
    return len(terms)


for h in (1, 2, 3, 5, 12, 57):
    n = check(h, 10)
    print(f"h={h}: exact discrepancy {h} at all n=2,5,...,{n}.")
