"""Construct graceful difference labels for unions of consistently directed cycles."""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from itertools import chain, combinations, combinations_with_replacement
from random import Random


CORES = {
    (): [(4, 3, 1, 2)],
    (3,): [(5, 1, 7, 2), (4, 6, 3)],
    (5,): [(1, 8, 6, 5), (9, 2, 3, 7, 4)],
    (3, 5): [(4, 11, 2, 8), (3, 12, 1), (5, 9, 6, 7, 10)],
}


def differences(cycles):
    return [b - a for cycle in cycles for a, b in zip(cycle, cycle[1:] + cycle[:1])]


def verify(cycles, lengths):
    n = sum(lengths)
    assert sorted(map(len, cycles)) == sorted(lengths)
    assert sorted(chain.from_iterable(cycles)) == list(range(1, n + 1))
    assert len(set(differences(cycles))) == n


def flexible_order(m, d):
    """Permutation p of 0,...,m with unique i+p[i] and endpoint gap d."""
    if not 1 <= d <= m:
        raise ValueError('endpoint gap must lie in [1,m]')
    order = list(range(m + 1))
    if d == m:
        return order
    if d == 1 and m % 2 == 0:
        k, shift = m + 1, 1
    else:
        k, shift = m if m % 2 else m - 1, m - d
    return order[shift:k] + order[:shift] + order[k:]


def append_cycle(cycles, order, closing):
    n = sum(map(len, cycles))
    m = len(order) - 1
    shift = m + 1
    core = [tuple(v + shift for v in cycle) for cycle in cycles]
    odd = []
    for i in range(m):
        odd.extend((shift - order[i], n + shift + 1 + i))
    odd.append(shift - order[m])
    if odd[0] - odd[-1] == -closing:
        odd.reverse()
    elif odd[0] - odd[-1] != closing:
        raise ValueError('permutation endpoints do not realize the closure')
    return core + [tuple(odd)]


class InsufficientClosures(ValueError):
    """The chosen centered construction has used every eligible signed closure."""


def construct(lengths):
    """Input lists the odd lengths only. Output includes the four-cycle first."""
    lengths = list(lengths)
    if any(k < 3 or k % 2 == 0 for k in lengths):
        raise ValueError('input must consist of odd lengths at least 3')
    small = tuple(k for k in (3, 5) if k in lengths)
    pending = sorted((k - 1) // 2 for k in lengths)
    for k in small:
        pending.remove((k - 1) // 2)
    cycles = list(CORES[small])
    n = sum(map(len, cycles))
    if pending and pending[-1] >= n + 1:
        m = pending.pop()
        order = list(range(m + 1))
        if (m - n - 1) % 2 == 0:
            order[-3:] = [m, m - 2, m - 1]
        cycles = append_cycle(cycles, order, order[-1] - order[0])
    occupied = set(differences(cycles))
    for m in pending:
        closing = next((s * d for d in range(1, m + 1) for s in (1, -1)
                        if s * d not in occupied), None)
        if closing is None:
            raise InsufficientClosures(f'no free signed closure of magnitude at most {m}')
        cycles = append_cycle(cycles, flexible_order(m, abs(closing)), closing)
        occupied.add(closing)
    verify(cycles, [4] + lengths)
    return cycles


def self_test():
    checks = Counter()
    for m in range(1, 121):
        for d in range(1, m + 1):
            p = flexible_order(m, d)
            assert sorted(p) == list(range(m + 1))
            assert len({i + v for i, v in enumerate(p)}) == m + 1
            assert abs(p[-1] - p[0]) == d
            checks['flexible permutations'] += 1
    for small, cycles in CORES.items():
        n = sum(map(len, cycles))
        verify(cycles, [4, *small])
        assert all(sum(abs(v) <= s for v in differences(cycles)) <= s + 2
                   for s in range(3, n))
        checks['base cores'] += 1
    for r in range(13):
        for lengths in combinations(range(3, 27, 2), r):
            construct(lengths)
            checks['all distinct odd lengths from 3 through 25'] += 1
    for lengths in combinations_with_replacement(range(3, 101, 2), 2):
        construct(lengths)
        checks['all unordered odd pairs from 3 through 99'] += 1
    for r in range(3, 7):
        for ms in combinations_with_replacement(range(3, 11), r):
            pending = list(ms)
            if pending[-1] >= 5:
                pending.pop()
            if all(m >= j + 2 for j, m in enumerate(pending, start=1)):
                construct([2 * m + 1 for m in ms])
                checks['certified multisets of 3 to 6 longer odd cycles'] += 1
    rng = Random(190811300)
    for _ in range(200):
        lengths = rng.sample(range(3, 203, 2), rng.randrange(3, 30))
        construct(lengths)
        checks['larger deterministic distinct-length samples'] += 1
    for label, count in checks.items():
        print(f'{count:>6}  {label}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('odd_lengths', type=int, nargs='*')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        for cycle in construct(args.odd_lengths):
            print(' '.join(map(str, cycle)))
