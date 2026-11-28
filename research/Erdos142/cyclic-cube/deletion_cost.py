"""Minimum old points to remove to admit x into an odd cyclic 3-AP-free set.

The objective counts all nonconstant cyclic progressions containing x. If the
original set is free, removing a minimum cover also makes the enlarged set free.
Only Python's standard library is required.
"""
from collections.abc import Iterable
from itertools import combinations
from random import Random


def deletion_cost(points: Iterable[int], x: int, modulus: int) -> int:
    """Compute the exact cost in linear time in the odd modulus."""
    if modulus < 1 or modulus % 2 == 0:
        raise ValueError("The modulus must be a positive odd integer")
    offsets = {(a-x) % modulus for a in points}
    if 0 in offsets:
        raise ValueError("The proposed point must be outside the set")
    seen = set()
    retained = 0
    for start in range(1, modulus):
        if start in seen:
            continue
        columns = []
        t = start
        while t not in seen:
            neg = -t % modulus
            seen.update((t, neg))
            states = [0]
            if t in offsets:
                states.append(1)
            if neg in offsets:
                states.append(-1)
            columns.append(states)
            t = 2*t % modulus
        assert t in (start, -start % modulus)
        wrap = 1 if t == start else -1
        maximum = 0
        for first in columns[0]:
            scores = {first: int(first != 0)}
            for states in columns[1:]:
                scores = {
                    state: max(
                        (score + int(state != 0) for last, score in scores.items()
                         if not state or last != state),
                        default=-modulus,
                    )
                    for state in states
                }
            maximum = max(maximum, max(
                (v for last, v in scores.items() if not first or first != wrap*last),
                default=0,
            ))
        retained += maximum
    return len(offsets) - retained


def exhaustive_cost(points, x, m):
    edges = [(a,b) for a,b in combinations(points,2)
             if (2*x-a-b)%m == 0 or (2*a-b-x)%m == 0 or (2*b-a-x)%m == 0]
    for k in range(len(points)+1):
        for removed in combinations(points,k):
            if all(a in removed or b in removed for a,b in edges):
                return k


if __name__ == "__main__":
    cases = 0
    for m in (1,3,5,7,9):
        for mask in range(1 << (m-1)):
            points = [a for a in range(1,m) if mask >> (a-1) & 1]
            assert deletion_cost(points,0,m) == exhaustive_cost(points,0,m)
            cases += 1
    rng = Random(142)
    for m in range(11,80,2):
        for _ in range(18):
            x = rng.randrange(m)
            points = rng.sample([a for a in range(m) if a!=x],rng.randrange(1,10))
            assert deletion_cost(points,x,m) == exhaustive_cost(points,x,m)
            cases += 1
    print(f"Verified {cases} exact deletion costs by independent exhaustive search.")
