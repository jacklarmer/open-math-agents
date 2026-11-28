"""Cross-check the optimized six-site scan against direct enumeration on small domains."""
import itertools
import random

import numpy as np

from flat import scan
import verify_base as base


def main():
    base.numba.set_num_threads(1)
    rng = random.Random(117_069_006)
    positives = negatives = 0
    for n in (23, 24):
        aps = [sum(1 << p for p in ap) for ap in base.progressions(n)]
        ends = {0, 23} if n == 24 else set()
        for _ in range(100):
            pool = sorted(ends | set(rng.sample([x for x in range(n) if x not in ends], rng.randint(5,9))))
            requested = np.array([sum(1 << x for x in bits) for bits in itertools.combinations(pool,6)
                                  if ends.issubset(bits)], dtype=np.int64)
            good = [int(m) for m in requested if all(int(m) & ap != ap for ap in aps)]
            domains = [[1 | (rng.randrange(32) << 1) for _ in range(2)] for _ in range(4)]
            # Coordinate 0 of each dense fiber is occupied, so these edges restrict the sparse pool.
            edges = [(0,0,0,0,s) for s in range(n) if s not in pool]
            edges.extend((*[rng.randrange(6) for _ in range(4)],rng.choice(pool))
                         for _ in range(rng.randrange(30)))
            expected = False
            for a,b,c,d in itertools.product(*domains):
                forbidden = {s for pa,pb,pc,pd,s in edges if all(
                    (mask >> p) & 1 for mask,p in ((a,pa),(b,pb),(c,pc),(d,pd)))}
                forbidden = sum(1<<s for s in forbidden)
                if any(m & forbidden == 0 for m in good):
                    expected = True
                    break
            possible = np.array([any(not (m & f) for m in domains[-1]) for f in range(64)])
            bits = np.packbits(possible, bitorder="little").view("<u4")
            result = scan(np.array(edges,np.int64),*[np.array(d,np.int64) for d in domains[:3]],bits,n,6)
            base.require((result[0]>=0) == expected, "disagreement with direct six-site oracle")
            positives += expected
            negatives += not expected
    base.require(positives and negatives, "unbalanced test controls")
    print(f"Pass: 200 direct comparisons, {positives} positive and {negatives} negative.")


if __name__ == "__main__":
    main()
