"""Integer certificate for MathOverflow 386159. Run with Python 3."""

from itertools import combinations, product
from math import comb


def balanced_pairs(n, parts):
    q, r = divmod(n, parts)
    return (parts - r) * comb(q, 2) + r * comb(q + 1, 2)


def small_width_arrangement(n):
    # The rational unit normals (a, b) / c give strip boundaries
    # 2n(ax + by) = ±c. This independently checks the regular-angle proof.
    lines = []
    for k in range(-(n // 2), n - n // 2):
        a, b, c = n**2 - k**2, 2 * n * k, n**2 + k**2
        assert a * a + b * b == c * c
        lines.extend([(2 * n * a, 2 * n * b, -c), (2 * n * a, 2 * n * b, c)])

    cells = set()
    crossings = 0
    for i, j in combinations(range(len(lines)), 2):
        a, b, c = lines[i]
        u, v, w = lines[j]
        z = a * v - b * u
        if not z:
            assert i // 2 == j // 2
            continue
        # Homogeneous coordinates (x/z, y/z) of the intersection.
        x, y = c * v - b * w, a * w - c * u
        if z < 0:
            x, y, z = -x, -y, -z
        assert x * x + y * y < z * z
        sides = [h * x + k * y - l * z for h, k, l in lines]
        assert sides.count(0) == 2
        signs = [s > 0 for s in sides]
        # A neighborhood of the crossing inside the disk realizes all four.
        for signs[i], signs[j] in product((False, True), repeat=2):
            cells.add(tuple(signs))
        crossings += 1

    covered = sum(any(s[2 * i] != s[2 * i + 1] for i in range(n)) for s in cells)
    assert crossings == 4 * comb(n, 2)
    assert len(cells) == 1 + 2 * n + crossings
    assert covered == 1 + 2 * n * (n - 1)
    return crossings, len(cells), covered


# sin(pi/7) < pi/7 < 22/49 < 9/20 < 1/2 = sin(pi/6).
# Thus beta = arcsin(9/20) is between pi/7 and pi/6, so the clique
# bounds at angular thresholds 2 beta and beta are respectively 3 and 6.
assert 22 * 20 < 9 * 49
assert 2 * 9 < 20
for n, first_loss, second_loss, target in ((13, 22, 8, 309), (16, 35, 14, 464), (24, 84, 36, 1033)):
    crossings, total, covered = small_width_arrangement(n)
    assert (balanced_pairs(n, 3), balanced_pairs(n, 6)) == (first_loss, second_loss)
    assert total - first_loss - second_loss == target < covered
    print(f"n={n}, width 1/{n}: {crossings} crossings, {total} cells, {covered} covered.")
    print(f"n={n}, width 9/10: at least {first_loss}+{second_loss} misses, at most {target} cells.")

# Also verify the four-interval calculation for the original 24-strip example.
assert 2 * 100**2 > 119**2  # implies 2 sin(pi/8) < 9/10
assert balanced_pairs(24, 4) == 60
assert 1 + 48 + 4 * comb(24, 2) - 60 == 1093
