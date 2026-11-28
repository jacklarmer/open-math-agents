"""Exact finite checks for centered equal-width strips. Angles are in units of pi."""

from fractions import Fraction
from itertools import combinations
from math import comb, lcm


def predicted(n, alpha):
    # ceil(1/alpha)-1, also when 1/alpha is integral.
    r = (alpha.denominator - 1) // alpha.numerator
    q, s = divmod(n, r)
    within_parts = (r - s) * comb(q, 2) + s * comb(q + 1, 2)
    exceptional = n == 2 * r + 1 and (2 * r + 1) * alpha < 2
    return 1 + 2 * n * n - 2 * (min(n, r) + within_parts - exceptional)


def angular_count(axes, grid, alpha):
    # Count close pairs and long consecutive gaps on the projective circle.
    threshold = grid * alpha.numerator // alpha.denominator
    small_pairs = sum(min(y - x, grid - (y - x)) <= threshold
                      for x, y in combinations(axes, 2))
    wide_gaps = sum(y - x > threshold
                    for x, y in zip(axes, (*axes[1:], axes[0] + grid)))
    return 1 + 2 * len(axes) ** 2 - 2 * (small_pairs + wide_gaps)


def geometric_count(axes, grid, alpha):
    """Count chord intersections and classify boundary arcs with rational angles."""
    half = alpha / 2
    directions = [Fraction(x, grid) for x in axes]
    chords = []
    for x in directions:
        # The two boundary lines cut the unit circle at sin(angle-x)=±sin(alpha/2).
        chords.append(tuple(sorted(((x + half) % 2, (x + 1 - half) % 2))))
        chords.append(tuple(sorted(((x - half) % 2, (x + 1 + half) % 2))))

    def cross(first, second):
        a, b = first
        c, d = second
        return a < c < b < d or c < a < d < b

    # Every line is tangent to the same smaller circle. At most two distinct
    # tangents pass through a point, so every interior crossing adds one face.
    faces = 1 + len(chords) + sum(cross(x, y) for x, y in combinations(chords, 2))
    endpoints = sorted({z for chord in chords for z in chord})
    outside = set()
    for a, b in zip(endpoints, (*endpoints[1:], endpoints[0] + 2)):
        sample = (a + b) / 2
        phases = [(sample - x) % 2 for x in directions]
        if any(min(s, abs(s - 1), 2 - s) < half for s in phases):
            continue
        # Every exterior cell reaches an open boundary arc by radial extension.
        # Equal side-sign vectors describe one convex cell.
        outside.add(tuple(s < 1 for s in phases))
    return faces - len(outside)


def balanced_witness(n, alpha):
    parts = min(n, (alpha.denominator - 1) // alpha.numerator)
    q, s = divmod(n, parts)
    step = (1 - parts * alpha) / (2 * parts * (n + 1))
    # Distinct directions in narrow neighborhoods of equally spaced centers.
    points = [Fraction(i, parts) + j * min(step, alpha / (2 * n))
              for i in range(parts) for j in range(q + (i < s))]
    grid = lcm(*(p.denominator for p in points))
    return tuple(int(p * grid) for p in points), grid


def run():
    cases = (
        (Fraction(1, 4), 14),
        (Fraction(2, 7), 14),
        (Fraction(3, 10), 15),
        (Fraction(2, 9), 16),
    )
    total = 0
    for alpha, grid in cases:
        for n in range(1, 10):
            best = -1
            winner = ()
            for rest in combinations(range(1, grid), n - 1):
                # Every nonempty grid configuration has a rotation containing 0.
                axes = (0, *rest)
                actual = angular_count(axes, grid, alpha)
                assert actual <= predicted(n, alpha), (axes, grid, alpha, actual)
                if actual > best:
                    best, winner = actual, axes
                total += 1
            assert geometric_count(winner, grid, alpha) == best
            axes, denominator = balanced_witness(n, alpha)
            cluster_value = geometric_count(axes, denominator, alpha)
            r = (alpha.denominator - 1) // alpha.numerator
            if n == 2 * r + 1 and n * alpha < 2:
                assert cluster_value + 2 == predicted(n, alpha)
                assert geometric_count(tuple(range(n)), n, alpha) == predicted(n, alpha)
            else:
                assert cluster_value == predicted(n, alpha)

    seven = tuple(range(7))
    print("Seven equally spaced axes at alpha=pi/4:",
          geometric_count(seven, 7, Fraction(1, 4)), "covered cells")
    equality = Fraction(2, 7)
    axes, denominator = balanced_witness(7, equality)
    print("Seven axes at alpha=2pi/7: regular arrangement",
          geometric_count(seven, 7, equality), "and balanced clusters",
          geometric_count(axes, denominator, equality))
    print(total, "finite configurations checked up to rotational anchoring.")


if __name__ == "__main__":
    run()
