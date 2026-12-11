"""Enumerate centered-unique outsider cliques after fixing the gcd-three pair."""

from collections import Counter
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
from time import monotonic


N = 420
FULL = (1 << N) - 1
OUTSIDE = [x for x in range(N) if x % 3 and gcd(x, N) > 1 and gcd(x - 3, N) > 1]


def rotate(bits, distance):
    distance %= N
    return ((bits << distance) & FULL) | bits >> (N - distance)


def extend(points, masks, x):
    updated = []
    own = 1
    for a, mask in zip(points, masks):
        shifted = rotate(mask, x - a)
        if shifted & mask:
            return
        updated.append(mask | shifted)
        shifted = rotate(own, a - x)
        if shifted & own:
            return
        own |= shifted
    return (*updated, own)


def main():
    start = monotonic()
    counts = Counter()
    first = {}
    digest = sha256()

    def visit(points, masks, options):
        size = len(points) - 2
        counts[size] += 1
        if size not in first:
            first[size] = points
        if size >= 6:
            digest.update((','.join(map(str, points)) + '\n').encode())
        for i, x in enumerate(options):
            new_masks = extend(points, masks, x)
            if new_masks is not None:
                new_options = [y for y in options[i+1:] if gcd(y-x, N) > 1]
                visit((*points, x), new_masks, new_options)

    visit((0, 3), (1 | 1 << 3, 1 | 1 << (N-3)), OUTSIDE)
    data = {'modulus': N, 'outsiderPool': OUTSIDE, 'countsByOutsiderCount': counts,
            'firstExamples': first, 'allSixOrMoreSHA256': digest.hexdigest(),
            'elapsedSeconds': round(monotonic()-start, 3)}
    Path(__file__).with_name('outsiders.json').write_text(json.dumps(data, indent=2)+'\n')
    print(counts, first, flush=True)


if __name__ == '__main__':
    main()
