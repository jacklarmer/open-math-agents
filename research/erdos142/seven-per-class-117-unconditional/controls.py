"""Compare the endpoint-free scan with an independent oracle on known and small cases."""
from datetime import datetime, timezone
from itertools import combinations, product
from math import comb
import random

import numba
import numpy as np

from verify import free_masks, pack, scan


# Connor Anderson's witness5, shifted right by one so bit x denotes x+1.
# https://github.com/connoranderson/open-math-agents/blob/cda7189238f3bdcc3625515bb13582b21013c0a4/research/erdos-142/finite-progression-free-bounds.lean
LOWER_MASK = 0xF3BD2E79DE97308F53DA7201E3DEF


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def mask_of(sites):
    return sum(1 << x for x in sites)


def progressions(n):
    return [tuple(range(a, a + 5*d, d))
            for d in range(1, (n-1)//4 + 1) for a in range(n-4*d)]


def internally_free(mask, aps):
    return all(mask & ap != ap for ap in aps)


def avoided_sites(edges, dense):
    forbidden = {e[4] for e in edges
                 if all((m >> i) & 1 for m, i in zip(dense, e[:4]))}
    return mask_of(forbidden)


def exercise(n, target, edges, dense, packed, expected, pool=None):
    result = scan(np.asarray(edges, dtype=np.int64).reshape(-1,5),
                  *(np.asarray(m, dtype=np.int32) for m in dense[:3]),
                  packed, n, target)
    ai, bi, ci, forbidden, sparse = map(int, result[:5])
    check((ai >= 0) == expected, f"scan disagrees with oracle at n={n}, target={target}")
    if ai >= 0:
        check(sparse >= 0 and sparse < 1 << n and sparse.bit_count() == target,
              "invalid sparse-mask cardinality or range")
        check(internally_free(sparse, [mask_of(ap) for ap in progressions(n)]),
              "returned sparse mask contains a progression")
        if pool is not None:
            check(not sparse & ~mask_of(pool), "returned sparse site outside the allowed pool")
        abc = [dense[0][ai], dense[1][bi], dense[2][ci]]
        possible_d = [d for d in dense[3] if not d & forbidden]
        check(bool(possible_d), "returned forbidden union has no compatible fourth mask")
        check(all(not sparse & avoided_sites(edges, [*abc, d]) for d in possible_d),
              "returned witness completes a crossing progression")
    return sparse


def endpoint_cases():
    # Every three-site mask is internally free. Check dense-domain endpoint handling too.
    generated = set(map(int, free_masks(24, 3)))
    check(len(generated) == comb(24,3) and
          all(mask_of(t) in generated for t in combinations(range(24), 3)),
          "long dense domain lost a three-site endpoint pattern")
    dense = [[1]] * 4
    packed = pack(np.array([f % 2 == 0 for f in range(64)]))
    count = 0
    for target in range(3,7):
        for endpoints in ([], [0], [23], [0,23]):
            pool = endpoints + [2,3,5,8,12,18][:target-len(endpoints)]
            edges = [(0,0,0,0,s) for s in range(24) if s not in pool]
            result = exercise(24, target, edges, dense, packed, True, pool)
            check(result == mask_of(pool), "exact long-fiber endpoint pattern lost")
            count += 1
    for pool in ([0,1,2,3,4], [3,8,13,18,23,9]):
        edges = [(0,0,0,0,s) for s in range(24) if s not in pool]
        exercise(24, len(pool), edges, dense, packed, False, pool)
        count += 1
    return count


def real_cases():
    aps = progressions(117)
    ap_masks = [mask_of(ap) for ap in aps]
    reflected = mask_of(116-x for x in range(117) if LOWER_MASK >> x & 1)
    for mask, sparse in ((LOWER_MASK,1), (reflected,0)):
        check(mask.bit_count() == 68 and internally_free(mask, ap_masks),
              "source mask failed the full 117-site test")
        fibers = [mask_of(x//5 for x in range(r,117,5) if mask >> x & 1)
                  for r in range(5)]
        check(fibers[sparse].bit_count() == 3 and
              ((fibers[sparse] & 1) != ((fibers[sparse] >> 23) & 1)),
              "source sparse fiber should have three sites and exactly one endpoint")
        order = [r for r in range(5) if r != sparse] + [sparse]
        edges = []
        for ap in aps:
            if (ap[1]-ap[0]) % 5:
                row = {x % 5: x//5 for x in ap}
                edges.append(tuple(row[r] for r in order))
        dense = [[fibers[r]] for r in order[:4]]
        # Enumerate ALL submasks of the complement of the unique D. Only these are feasible.
        length = len(range(order[3],117,5))
        complement = ((1 << length)-1) ^ dense[3][0]
        possible = np.zeros(1 << length, dtype=np.bool_)
        f = complement
        while True:
            possible[f] = True
            if not f:
                break
            f = (f-1) & complement
        chosen = exercise(24, 3, edges, dense, pack(possible), True)
        lifted = {r: fibers[r] for r in order[:4]}
        lifted[sparse] = chosen
        reconstructed = mask_of(x for x in range(117) if lifted[x%5] >> (x//5) & 1)
        check(reconstructed.bit_count() == 68 and internally_free(reconstructed, ap_masks),
              "reconstructed mask failed the independent 117-site test")
    return 2


def random_cases():
    rng = random.Random(117069)
    positives = negatives = 0
    for n, target in product((23,24), range(3,7)):
        aps = [mask_of(ap) for ap in progressions(n)]
        for trial in range(20):
            pool = sorted(rng.sample(range(n), rng.randint(target-1, target+2)))
            sparse_options = [m for choice in combinations(pool,target)
                              if internally_free(m := mask_of(choice), aps)]
            dense = [[1 | (rng.randrange(32) << 1) for _ in range(2)] for _ in range(4)]
            edges = [(0,0,0,0,s) for s in range(n) if s not in pool]
            edges.extend((*[rng.randrange(6) for _ in range(4)], rng.choice(pool))
                         for _ in range(rng.randrange(24)))
            expected = any(any(not m & avoided for m in sparse_options)
                           for d in product(*dense) for avoided in [avoided_sites(edges, d)])
            possible = np.array([any(not d & f for d in dense[3]) for f in range(64)])
            exercise(n, target, edges, dense, pack(possible), expected, pool)
            positives += expected
            negatives += not expected
    check(positives and negatives, "random controls should cover both outcomes")
    return positives, negatives


def main():
    numba.set_num_threads(1)
    endpoint = endpoint_cases()
    real = real_cases()
    yes, no = random_cases()
    print(f"PASS controls: {endpoint} endpoint/selector, {real} real 68-point, "
          f"{yes} random positive, {no} random negative. "
          f"UTC {datetime.now(timezone.utc).isoformat(timespec='seconds')}")


if __name__ == "__main__":
    main()
