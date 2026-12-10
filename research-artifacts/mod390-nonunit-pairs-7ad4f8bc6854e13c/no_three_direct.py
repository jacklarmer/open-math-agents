"""Independent positive-subset-sum replay, including an explicit affine normalization check."""

from itertools import combinations
from math import gcd
import json
from pathlib import Path
from time import monotonic
import sys

N = 390
full = (1 << N) - 1
pivots = {5, 13, 15, 39, 65, 195}


def validate_normalization():
    units = [u for u in range(N) if gcd(u,N) == 1]
    classes = set()
    for d in range(1,N,2):
        if gcd(d,N) not in (1,3):
            g = gcd(d,N)
            assert any((u*d)%N == g for u in units)
            classes.add(g)
    assert classes == pivots


def direct(pivot):
    def shift(mask, d):
        d %= N
        return ((mask << d) & full) | (mask >> (N-d))

    # Construct compatibility from the three residue coordinates, independently of gcd.
    def compatible(x,y):
        return any((x-y)%p == 0 for p in (2,5,13))

    candidates = [x for x in range(N) if x not in (0,pivot) and compatible(x,0) and compatible(x,pivot)]
    compatible_after = {x:sum(1<<y for y in candidates if x < y and compatible(x,y)) for x in candidates}
    survivors = []

    def search(points, old_sums, pool):
        if len(points) == 9:
            survivors.append(points)
            return
        while pool.bit_count() >= 9-len(points):
            bit = pool & -pool
            pool ^= bit
            x = bit.bit_length()-1
            tail = pool & compatible_after[x]
            if tail.bit_count() < 8-len(points):
                continue
            new_sums = []
            for a, mask in zip(points, old_sums):
                extra = shift(mask, x-a)
                if mask & extra:
                    break
                new_sums.append(mask | extra)
            else:
                mask = 1
                for a in points:
                    extra = shift(mask, a-x)
                    if mask & extra:
                        break
                    mask |= extra
                else:
                    search(points+(x,),new_sums+[mask],tail)

    search((0,pivot),[1 | (1<<pivot),1 | (1<<(N-pivot))],sum(1<<x for x in candidates))
    return len(survivors), survivors[:1]


if __name__ == '__main__':
    g = int(sys.argv[1])
    assert g in pivots
    then = monotonic()
    validate_normalization()
    count, examples = direct(g)
    out = {'pivot':g, 'count':count, 'examples':examples, 'elapsed':round(monotonic()-then,3)}
    payload = json.dumps(out,indent=2)+'\n'
    Path(__file__).with_name(f'no-three-direct-{g}.json').write_text(payload, encoding='utf8')
    print(payload)
