"""Check the possible projections modulo 110 when 0 is the only even point.

All eight odd points are multiples of 5 or 11. A fiber modulo 110 may contain
at most three centered subset sums in a collision-free lift to Z/330.
"""
from itertools import combinations
from math import gcd

MODULUS = 110
FULL = (1 << MODULUS) - 1
AXES = tuple(x for x in range(1, MODULUS, 2) if x % 5 == 0 or x % 11 == 0)
UNITS = tuple(u for u in range(1, MODULUS) if gcd(u, MODULUS) == 1)


def rotate(bits, shift):
    return ((bits << shift) & FULL) | (bits >> (MODULUS - shift))


def fits(points, anchor):
    low, high = 1, 0
    for x in points:
        if x == anchor:
            continue
        shift = (x - anchor) % MODULUS
        other_low, other_high = rotate(low, shift), rotate(high, shift)
        carry = low & other_low
        if (high & other_high) or (carry & (high | other_high)):
            return False
        low ^= other_low
        high ^= other_high ^ carry
    return True


def canonical(points):
    return min(tuple(sorted((u*x) % MODULUS for x in points)) for u in UNITS)


def direct_fits(points, anchor):
    counts = [1] + [0] * (MODULUS - 1)
    for x in points:
        if x != anchor:
            delta = (x - anchor) % MODULUS
            counts = [c + counts[(r - delta) % MODULUS] for r, c in enumerate(counts)]
    return max(counts) <= 3


if __name__ == '__main__':
    profiles = list(combinations(AXES, 8))
    survivors = []
    direct_survivors = []
    for odd in profiles:
        points = (0,) + odd
        if all(fits(points, a) for a in points):
            survivors.append(odd)
        if all(direct_fits(points, a) for a in points):
            direct_survivors.append(odd)
    assert direct_survivors == survivors
    reps = sorted({canonical(odd) for odd in survivors})
    print(f'{len(AXES)} possible odd residues, {len(profiles)} profiles, '
          f'{len(survivors)} survive, {len(reps)} orbits')
    for row in reps:
        print(row)
