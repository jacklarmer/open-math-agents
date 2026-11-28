"""Replay the exhaustive disjoint-neighborhood argument without a solver."""

from collections import Counter
from itertools import combinations


def exclude(d):
    n = 1 << (d-1)
    target = n // (d-1)
    centers = [v for v in range(2*n) if v.bit_count() % 2 == 0]
    right = [v for v in range(2*n) if v.bit_count() % 2 == 1]
    rank = {v: i for i, v in enumerate(right)}
    nb = {v: sum(1 << rank[v ^ (1 << j)] for j in range(d)) for v in centers}
    # Each row is (number of centers, occupied vertices on the other side).
    rows = [(1, nb[v]) for v in centers]
    rows.extend((2, nb[u] | nb[v]) for u, v in combinations(centers, 2)
                if (u ^ v).bit_count() == 2)
    rows.extend((0, 1 << i) for i in range(n))
    fixed = nb[0] | nb[3]
    assert fixed.bit_count() == 2*d-2

    covering = [0]*n
    of_type = [0, 0, 0]
    for row_id, (size, occupied) in enumerate(rows):
        of_type[size] |= 1 << row_id
        for j in range(n):
            if occupied & (1 << j):
                covering[j] |= 1 << row_id
    conflicts = []
    for _, occupied in rows:
        forbidden = 0
        for j in range(n):
            if occupied & (1 << j):
                forbidden |= covering[j]
        conflicts.append(forbidden)
    full = (1 << n)-1
    fixed_index = rows.index((2, fixed))
    visits = Counter()

    def has_cover(uncovered, available, needed, pairs):
        visits[pairs] += 1
        if not uncovered:
            return needed == (0, 0, 0)
        usable = available
        for size, count in enumerate(needed):
            if not count:
                usable &= ~of_type[size]
        candidates = None
        bits = uncovered
        while bits:
            bit = bits & -bits
            through_here = usable & covering[bit.bit_length()-1]
            if not through_here:
                return False
            if candidates is None or through_here.bit_count() < candidates.bit_count():
                candidates = through_here
            bits ^= bit
        while candidates:
            bit = candidates & -candidates
            i = bit.bit_length()-1
            size, occupied = rows[i]
            counts = list(needed)
            counts[size] -= 1
            if has_cover(uncovered ^ occupied, available & ~conflicts[i], tuple(counts), pairs):
                return True
            candidates ^= bit
        return False

    for pairs in range(target//2, -1, -1):
        singles = target-2*pairs
        spare = n-d*singles-(2*d-2)*pairs
        if spare < 0:
            continue
        assert pairs > 0  # At least one pair is forced in both instances.
        available = ((1 << len(rows))-1) & ~conflicts[fixed_index]
        assert not has_cover(full ^ fixed, available, (spare, singles, pairs-1), pairs)
    print(f"Q{d}, threshold {d-1}: impossible. Nodes by pair count: {dict(visits)}")


def verify_one_hole():
    d=7
    evens=[v for v in range(1,1<<d) if v.bit_count()%2==0]
    idx={v:i for i,v in enumerate(evens)}
    def neighbors(u):
        return sum(1<<idx[u^(1<<i)] for i in range(d) if u^(1<<i))
    def add(comps, nb):
        merged=nb
        cycles=0
        separate=[]
        for support,c in comps:
            common=nb&support
            if common:
                cycles += c+common.bit_count()-1
                if cycles>1:return None
                merged |= support
            else:
                separate.append((support,c))
        return separate+[(merged,cycles)]
    options=[v for v in range(1<<d) if v.bit_count()>=3 and v.bit_count()%2]
    nb={v:neighbors(v) for v in range(1<<d) if v.bit_count()%2}
    for q in [2,3]:
        fixed=[1<<i for i in range(q)]
        comps=[]
        for x in fixed:
            comps=add(comps,nb[x])
        hist=[0]*11
        def rec(state,chosen,opts):
            hist[len(chosen)]+=1
            if len(chosen)==10:return chosen
            valid=[]
            for x in opts:
                cur=add(state,nb[x])
                if cur is not None:valid.append((x,cur))
            if len(chosen)+len(valid)<10:return None
            for i,(x,cur) in enumerate(valid):
                if len(chosen)+len(valid)-i<10:break
                found=rec(cur,chosen+[x],[y for y,_ in valid[i+1:]])
                if found:return found
            return None
        sol=rec(comps,fixed,options)
        print("hole neighbors",q,"valid ten centers",sol,"nodes",sum(hist),flush=True)
        assert sol is None


def check_orientation(d, k, masks):
    assert len(masks) == 1 << d and all(0 <= x < 1 << d for x in masks)
    for u, mask in enumerate(masks):
        for i in range(d):
            v = u ^ (1 << i)
            assert bool(mask & (1 << i)) != bool(masks[v] & (1 << i))
    hist = Counter(x.bit_count() for x in masks)
    count = sum(n for j, n in hist.items() if j >= k)
    assert count == min(1 << d, d*(1 << (d-1))//k)
    print(f"Q{d}, threshold {k}: {count} attainable. Indegrees: {dict(sorted(hist.items()))}")


if __name__ == "__main__":
    exclude(7)
    exclude(8)
    verify_one_hole()
    centers = [0, 15, 51, 60, 85, 90, 102, 105]
    assert all((u ^ v).bit_count() == 4 for u, v in combinations(centers, 2))
    print("Q7, threshold 6: 72 attainable.")
    check_orientation(5, 3, [
        31, 0, 0, 11, 0, 21, 22, 7, 0, 13, 11, 22,
        13, 26, 14, 25, 0, 21, 26, 19, 22, 11, 13, 28,
        26, 25, 21, 14, 28, 7, 19, 0,
    ])
    check_orientation(6, 5, [
        62, 55, 0, 61, 0, 59, 47, 0, 55, 62, 61, 0,
        59, 0, 0, 31, 0, 47, 59, 0, 61, 0, 31, 62,
        47, 0, 0, 31, 0, 31, 55, 0, 0, 31, 47, 0,
        62, 1, 0, 55, 31, 0, 0, 59, 0, 61, 62, 47,
        61, 0, 31, 62, 0, 55, 59, 0, 0, 59, 55, 32,
        62, 47, 0, 61,
    ])
    check_orientation(7, 5, [
        94, 55, 121, 0, 91, 0, 109, 110, 87, 94, 0, 93,
        0, 59, 103, 0, 47, 0, 0, 59, 0, 61, 118, 55,
        0, 79, 91, 0, 61, 0, 94, 31, 115, 2, 0, 61,
        61, 110, 31, 0, 109, 124, 110, 55, 115, 0, 0, 107,
        0, 115, 55, 0, 110, 93, 0, 87, 124, 107, 62, 109,
        0, 117, 122, 59, 47, 118, 0, 109, 0, 107, 31, 0,
        0, 59, 79, 0, 110, 103, 0, 93, 122, 107, 124, 117,
        87, 124, 0, 115, 115, 0, 16, 91, 124, 117, 62, 79,
        0, 93, 118, 79, 109, 0, 122, 115, 61, 0, 59, 118,
        0, 93, 118, 59, 91, 0, 64, 87, 62, 31, 109, 0,
        0, 61, 110, 47, 87, 0, 0, 107,
    ])
