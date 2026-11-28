"""List all minimum 12-AP hitting sets at lengths just past Kullmann's count table."""
import argparse
from twelve_term import progressions

# Index j-1 stores the first length requiring j marks (Kullmann).
THRESHOLDS = (12, 23, 34, 45, 56, 67, 78, 89, 100, 111, 123, 124, 125)
MINIMUM = {123: 11, 124: 12, 125: 13}

def covers(n, cap):
    aps = sorted(progressions(n), key=lambda ap: ap[-1])
    all_aps = (1 << len(aps)) - 1
    containing = [
        sum(1 << i for i, ap in enumerate(aps) if x in ap)
        for x in range(n + 1)
    ]

    def add(marked, missing):
        remaining = cap - len(marked)
        if not remaining:
            if not missing:
                yield marked
            return
        last = marked[-1] if marked else 0
        # After adding x, its strict suffix has only remaining-1 available marks.
        first = max(last + 1, n - THRESHOLDS[remaining - 1] + 1)
        # The earliest-ending unhit progression needs a mark by its end.
        end = n - remaining + 1
        if missing:
            earliest = (missing & -missing).bit_length() - 1
            end = min(end, aps[earliest][-1])
        # Consecutive subintervals give additional upper bounds on the next mark.
        for j, previous in enumerate(reversed((0,) + marked), 1):
            end = min(end, previous + THRESHOLDS[j - 1])
        for x in range(first, end + 1):
            yield from add(marked + (x,), missing & ~containing[x])
    yield from add((), all_aps)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, choices=MINIMUM)
    parser.add_argument('--list', action='store_true')
    args = parser.parse_args()
    n, cap = args.n, MINIMUM[args.n]
    solutions = set(covers(n, cap))
    reflected = {tuple(n + 1 - x for x in reversed(a)) for a in solutions}
    assert reflected == solutions
    for a in solutions:
        assert len(a) == cap and all(set(a).intersection(ap) for ap in progressions(n))
    fixed = sum(a == tuple(n + 1 - x for x in reversed(a)) for a in solutions)
    print(f'N={n}, marks={cap}, sets={len(solutions)}, '
          f'reflection-fixed={fixed}, reflection-orbits={(len(solutions)+fixed)//2}')
    if args.list:
        for a in sorted(solutions):
            print(*a)
