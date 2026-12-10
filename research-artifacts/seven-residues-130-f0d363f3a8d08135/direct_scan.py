"""Independent exhaustive check of internal centered collisions in a cyclic group.

Translate the first endpoint of a shortest circular gap to zero. The next point
is its gap length, and every later gap, including the wrap to zero, is at least
this long. Check distinct subset sums at every center by direct bitset addition.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
from time import monotonic


def scan(modulus, size, gap):
    full = (1 << modulus) - 1
    counts = Counter()
    example = None

    def shift(bits, delta):
        delta %= modulus
        return ((bits << delta) & full) | (bits >> (modulus-delta))

    def grow(points, sums):
        nonlocal example
        k = len(points)
        counts[k] += 1
        if k == size:
            if example is None:
                example = points
            return
        for x in range(points[-1] + gap, modulus - gap * (size-k) + 1):
            updated = []
            for center, before in zip(points, sums):
                after = shift(before, x-center)
                if before & after:
                    break
                updated.append(before | after)
            else:
                new = 1
                for old in points:
                    after = shift(new, old-x)
                    if new & after:
                        break
                    new |= after
                else:
                    grow(points + (x,), updated + [new])

    if not (1 <= gap <= modulus//size):
        raise ValueError('gap is outside the possible range')
    grow((0, gap), [1 | (1 << gap), 1 | (1 << (modulus-gap))])
    return counts[size], example


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('modulus', type=int)
    p.add_argument('size', type=int)
    p.add_argument('--start', type=int, default=1)
    p.add_argument('--end', type=int)
    args = p.parse_args()
    last = args.end or args.modulus//args.size
    then = monotonic()
    answer = {}
    for gap in range(args.start, last+1):
        answer[gap] = scan(args.modulus, args.size, gap)
    report = {'modulus': args.modulus, 'size': args.size, 'shortestGapRepresentatives': answer,
              'seconds': round(monotonic()-then, 3)}
    output = json.dumps(report, indent=2) + '\n'
    name = f'direct-{args.modulus}-{args.size}-{args.start}-{last}.json'
    Path(__file__).with_name(name).write_text(output, encoding='utf8')
    print(output)
