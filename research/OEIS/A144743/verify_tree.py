"""Exclude A144743 terms as the largest coordinate of a nontrivial Vieta triple.

Usage: python a144743-tree.py 8 9 10
The reduction from OEIS A130282 to these trees is in Left to Solve's
reductions/oeis-a144743.R2.lean. All comparisons use integers.
"""
import argparse
from math import isqrt
from time import monotonic


def seed(j):
    return j, j + 1, 2*j*(j+1) - 1


def top(j, path):
    x, y, z = seed(j)
    for keep_first in path:
        if keep_first:
            x, y, z = x, z, 2*x*z-y
        else:
            x, y, z = y, z, 2*y*z-x
    return z


def test_target(target):
    # For any fixed word, top(j, word) strictly increases with j >= 2.
    # At each upward move the new top exceeds the preceding top. Therefore
    # the admissible j at a child are a prefix of the admissible j at its parent.
    largest_seed = (isqrt(2*target+3)-1)//2
    assert seed(largest_seed)[2] <= target < seed(largest_seed+1)[2]
    stack = [(b"", seed(2), largest_seed)]
    words = deepest = 0
    while stack:
        path, (x,y,z), last = stack.pop()
        if z > target:
            continue
        words += 1
        deepest = max(deepest,len(path))
        # z is the least top for this word. In particular last >= 2.
        lo = 2
        hi = last + 1
        while lo + 1 < hi:
            mid = (lo+hi)//2
            if top(mid,path) <= target:
                lo = mid
            else:
                hi = mid
        assert (z if lo == 2 else top(lo,path)) <= target < top(lo+1,path)
        if (z if lo == 2 else top(lo,path)) == target:
            raise ValueError(f"Witness for j={lo}, word={list(path)}")
        stack.append((path+b"\x01",(x,z,2*x*z-y),lo))
        stack.append((path+b"\x00",(y,z,2*y*z-x),lo))
    return words, deepest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indices",type=int,nargs="+")
    wanted = set(parser.parse_args().indices)
    term = 3
    for i in range(max(wanted)+1):
        if i in wanted:
            start = monotonic()
            words, deepest = test_target(term)
            print(f"n={i} digits={len(str(term))} words={words} max_depth={deepest} "
                  f"seconds={monotonic()-start:.2f} no solutions",flush=True)
        term = term*term-term-1
