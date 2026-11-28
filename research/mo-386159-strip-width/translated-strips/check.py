"""Exact arithmetic for four families of translated strips in the unit disk."""

from fractions import Fraction as F
from itertools import combinations, product


BASE_ROTATION = (F(341, 541), F(420, 541))
OFFSET = F(19, 100)
LOW, HIGH = F(3, 8), F(21, 50)
MIX = (F(1, 5), F(3, 10), F(3, 10), F(1, 5))
COUNTS = (2, 3, 3, 2)


def rotate(z, w):
    return (z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0])


def directions(rotation, n):
    z = (F(1), F(0))
    for _ in range(n):
        yield z
        z = rotate(z, rotation)


def dot(u, v):
    return u[0]*v[0] + u[1]*v[1]


def intersect(u, v, b, c):
    determinant = u[0]*v[1] - v[0]*u[1]
    if determinant == 0:
        return None
    return ((b*v[1]-c*u[1])/determinant, (u[0]*c-v[0]*b)/determinant)


def corner(u, v, signs, half_width):
    s, t = signs
    return intersect(u, v, OFFSET+s*half_width, OFFSET+t*half_width)


def certified_pairs(normals):
    """Certify each corner is always inside or always outside the disk."""
    assert all(dot(u, u) == 1 for u in normals)
    counts = {}
    worst = F(0)
    for i, j in combinations(range(len(normals)), 2):
        eligible = []
        for signs in product((-1, 1), repeat=2):
            endpoints = [corner(normals[i], normals[j], signs, a) for a in (LOW, HIGH)]
            largest = max(dot(x, x) for x in endpoints)
            if largest < 1:
                eligible.append(signs)
                worst = max(worst, largest)
            else:
                x, y = endpoints
                displacement = (y[0]-x[0], y[1]-x[1])
                # The closest point on the segment of possible corners.
                t = max(0, min(1, -dot(x, displacement)/dot(displacement, displacement)))
                closest = (x[0]+t*displacement[0], x[1]+t*displacement[1])
                assert dot(closest, closest) > 1
        counts[i, j] = len(eligible)
    return counts, worst


def check_no_triples(normals):
    """No three boundary lines concur at any half-width in the closed band."""
    for u, v, w in combinations(normals, 3):
        x0 = intersect(u, v, OFFSET, OFFSET)
        constant = dot(w, x0)-OFFSET
        for s, t, p in product((-1, 1), repeat=3):
            slope = dot(w, intersect(u, v, s, t))-p
            if slope == 0:
                assert constant != 0
            else:
                assert not LOW <= -constant/slope <= HIGH


def count_disk_cells(normals, a):
    """Count arrangement cells and exactly enumerate the uncovered sign regions."""
    lines = [(u, OFFSET+s*a) for u in normals for s in (-1, 1)]
    assert abs(OFFSET) < a and all(abs(b) < 1 for u, b in lines)
    vertices = []
    for (u, b), (v, c) in combinations(lines, 2):
        x = intersect(u, v, b, c)
        if x is not None and dot(x, x) < 1:
            vertices.append(x)
    assert len(vertices) == len(set(vertices)), 'multiple lines meet in the disk'
    # An uncovered sign region is described by exterior closed half-planes.
    # Its closest point to the origin lies on a line at its foot, or at a
    # crossing of two lines. If its squared distance is <1, radial expansion
    # gives a point satisfying every exterior inequality strictly in the disk.
    candidates = vertices + [(b*u[0], b*u[1]) for u, b in lines]
    uncovered = set()
    for x in candidates:
        linear = [dot(x, u)-OFFSET for u in normals]
        if all(abs(s) >= a for s in linear):
            uncovered.add(tuple(s > 0 for s in linear))
    total = 1+len(lines)+len(vertices)
    return len(vertices), len(uncovered), total-len(uncovered)


def run():
    axes = list(directions(BASE_ROTATION, 4))
    counts, worst = certified_pairs(axes)
    assert list(counts.values()) == [4, 4, 3, 4, 4, 4]
    # The diagonal 2 is the limiting count between two distinct, nearby normals
    # of one type, arising from the two equal-sign boundary pairs.
    coefficient = sum(w*w for w in MIX) + sum(MIX[i]*MIX[j]*n
                                               for (i, j), n in counts.items())
    assert coefficient == F(17, 10)
    print('interior corners throughout the interval:', counts)
    print('largest certified endpoint squared norm:', worst, '=', float(worst))
    print('covered-cell limiting coefficient at least:', coefficient)

    # tan(delta/2)=1/10000 gives a second exact rotation in each cluster.
    t = F(1, 10000)
    fine = ((1-t*t)/(1+t*t), 2*t/(1+t*t))
    for multiplicities, expected in [((2, 2, 2, 2), (100, 7, 110)),
                                     ((2, 3, 2, 2), (128, 7, 140)),
                                     (COUNTS, (160, 7, 174))]:
        normals = [rotate(u, v) for u, m in zip(axes, multiplicities)
                   for v in directions(fine, m)]
        fine_counts, fine_worst = certified_pairs(normals)
        assert sum(fine_counts.values()) == expected[0]
        check_no_triples(normals)
        # For every sign vector, increasing width gives nested exterior
        # regions. The same number at the two endpoints proves constancy.
        for a in (LOW, F(2, 5), HIGH):
            assert count_disk_cells(normals, a) == expected
        print('throughout the interval:', multiplicities, 'multiplicities;',
              expected, 'crossings / uncovered / covered;',
              'max endpoint squared norm', float(fine_worst))


if __name__ == '__main__':
    run()
