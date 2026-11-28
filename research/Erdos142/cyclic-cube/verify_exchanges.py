"""Certify all exchanges making at most five deletions from square.json.

Run with Python 3.10 or newer, with assertions enabled.
"""
from array import array
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys


def square_points(filename):
    data = json.loads(filename.read_text(encoding="utf-8-sig"))
    digits = data["digits"]
    base = [a + 275*((b+t) % 275)
            for a,t in zip(digits, data["shifts"], strict=True) for b in digits]
    points = base + data["extras"]
    assert len(set(points)) == len(points) == 1610
    assert all(0 <= a < 75625 for a in points)
    return sorted(points)


def blocking_pairs(points, n):
    """List all old pairs completing each possible outside residue.

    Pack two list indices into one unsigned integer to limit memory usage.
    """
    width = (len(points)-1).bit_length()
    mask = (1 << width) - 1
    edges = [array("I") for _ in range(n)]
    for j,b in enumerate(points):
        for i in range(j):
            a = points[i]
            packed = (j << width) | i
            edges[(2*a-b) % n].append(packed)
            edges[(2*b-a) % n].append(packed)
            s = a+b
            edges[((s + (s % 2)*n)//2) % n].append(packed)
    # No distinct old pair completes to another member of the old set.
    assert all(not edges[a] for a in points)
    return edges, width, mask


def small_covers(edges, width, mask, limit):
    """Return every inclusion-minimal vertex cover of size at most limit."""
    used = set()
    for packed in edges:
        i,j = packed & mask, packed >> width
        if i not in used and j not in used:
            used.update((i,j))
            # Pairwise disjoint edges require distinct deleted points.
            if len(used) > 2*limit:
                return []
    pairs = [(e & mask,e >> width) for e in edges]
    found = set()

    def branch(removed, start):
        for k in range(start,len(pairs)):
            i,j = pairs[k]
            if i not in removed and j not in removed:
                if len(removed) < limit:
                    branch(removed | {i}, k+1)
                    branch(removed | {j}, k+1)
                return
        found.add(frozenset(removed))

    branch(set(),0)
    return [c for c in found if not any(d < c for d in found)]


def verify(filename):
    n = 75625
    limit = 5
    points = square_points(filename)
    members = set(points)
    edges, width, mask = blocking_pairs(points,n)
    witnesses = {}
    histogram = Counter()
    for x, blocked_by in enumerate(edges):
        if x in members:
            continue
        covers = small_covers(blocked_by,width,mask,limit)
        if covers:
            witnesses[x] = [frozenset(points[i] for i in c) for c in covers]
            histogram[min(map(len,covers))] += 1
    expected = {3:2, 5:580}
    assert histogram == expected
    print("Outside sites by exact cost from 0 through 5:",
          [histogram[i] for i in range(limit+1)])

    # A site of cost five specifies an entire removal set if it is enabled.
    # The only remaining sites are the two of cost three. Enumerate unions
    # of their small covers too. Any unlisted removal set can enable at most
    # one site unless it contains a union of the two cheap sites' covers.
    grouped = defaultdict(set)
    cheap = {}
    for x,covers in witnesses.items():
        for c in covers:
            grouped[c].add(x)
        smaller = [c for c in covers if len(c)<limit]
        if smaller:
            cheap[x] = smaller
    assert set(cheap) == {32386,62636}
    assert all(len(covers)==8 and all(len(c)==3 for c in covers)
               for covers in cheap.values())
    left,right = cheap[32386],cheap[62636]
    min_joint_cost = min(len(c | d) for c in left for d in right)
    assert min_joint_cost==5
    for c in left:
        for d in right:
            if len(c | d) <= limit:
                grouped.setdefault(c | d,set())
    counts = Counter()
    for removed, possible in grouped.items():
        possible.update(x for x,covers in cheap.items() if any(c<=removed for c in covers))
        counts[len(possible)] += 1
        if len(possible)>1:
            assert possible==set(cheap) and len(removed)==5
            a,b = sorted(possible)
            # If both new sites are used, their shared midpoint or their two
            # endpoint completions cannot remain among the undeleted points.
            c = ((a+b)*pow(2,-1,n)) % n
            blockers = {(2*a-b)%n, (2*b-a)%n, c} & members
            assert blockers == {2136,17261} and blockers-removed
    assert counts == {1:3496, 2:32}
    print("The only cost-three sites are 32386 and 62636, with eight covers each.")
    print("All 32 five-deletion sets permitting two individual sites retain")
    print("a progression through both. Maximum simultaneous insertions with")
    print("exactly 0, 1, 2, 3, 4, 5 deletions: 0, 0, 0, 1, 1, 1.")

    # Give one exchange attaining the upper bound with three deletions.
    # Additional deletions can only remove progressions.
    deleted = {2136,12227,53868}
    assert deleted in cheap[32386]
    final = (members-deleted) | {32386}
    assert len(final)==1608
    assert all((2*a-b)%n not in final and (2*b-a)%n not in final
               for a,b in combinations(final,2))
    print("Attained by replacing 2136, 12227, 53868 with 32386.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python's -O option")
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("square.json")
    verify(path)
