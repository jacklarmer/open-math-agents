"""Measure the six-element obstruction in even cyclic quotients of the nine-residue problem."""

import argparse
from collections import Counter
from functools import reduce
from itertools import combinations
import json
from math import gcd
from operator import or_
from pathlib import Path
from time import monotonic


def residues(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def first_collision(points, modulus):
    for center in points:
        sums = {0}
        for x in points:
            if x == center:
                continue
            other = {(s + x - center) % modulus for s in sums}
            if sums & other:
                return True
            sums |= other
    return False


def run(n, internal_size=None, anchor=1):
    modulus = 3 * n
    all_residues = (1 << n) - 1
    outside = [u for u in range(modulus) if u % 3]
    cross = [sum(1 << u for u in outside if gcd(u - 3*x, modulus) > 1) for x in range(n)]
    stats = Counter()
    examples = {}
    size = internal_size if internal_size is not None else 6

    def rot(mask, j):
        j %= n
        return ((mask << j) & all_residues) | (mask >> (n - j))

    def extend(mask, j):
        return mask | rot(mask, j) | rot(mask, -j)

    def terminal(xs, rows, available):
        stats['sevenCores'] += 1
        union = reduce(or_, rows)
        shift = reduce(or_, (rot(mask, 2*a) for a,mask in zip(xs,rows)))
        stats['fullDifference'] += (union == all_residues)
        stats['fullShiftedDifference'] += (shift == all_residues)
        stats['outsidePoolSizes:'+str(available.bit_count())] += 1
        inside = tuple(3*x for x in xs)
        for u,v in combinations(list(residues(available)),2):
            if gcd(u-v,modulus) == 1: continue
            stats['twoOutsidePairs'] += 1
            if u%3==v%3:
                if (union>>((v-u)//3 % n)) & 1:
                    stats['sameClassEliminated'] += 1; continue
            else:
                if (shift>>((v+u)//3 % n)) & 1:
                    stats['differentClassEliminated'] += 1; continue
            stats['survivesDifferenceTests'] += 1
            if not first_collision(inside+(u,v),modulus):
                stats['counterexamples'] += 1
                examples.setdefault('counterexample',inside+(u,v))

    def grow(xs, rows, pool, available):
        if len(xs) == size:
            terminal(xs, rows, available)
            return
        while pool.bit_count() >= size - len(xs):
            bit = pool & -pool
            pool ^= bit
            b = bit.bit_length() - 1
            new = 1
            tail = pool
            updated = []
            for a, row in zip(xs, rows):
                j = (a-b) % n
                if (new >> j) & 1:
                    break
                new = extend(new, j)
                next_row = extend(row, -j)
                updated.append(next_row)
                tail &= ~rot(next_row, a)
            else:
                grow(xs + (b,), updated + [new], tail & ~rot(new, b), available & cross[b])

    then = monotonic()
    row = extend(1, anchor)
    grow((0, anchor), [row, row], all_residues & ~(row | rot(row, anchor)), cross[0] & cross[anchor])
    return {'modulus': modulus, 'quotient': n, 'internalSize': size, 'anchor': anchor, 'counts': stats, 'examples': examples,
            'seconds': round(monotonic()-then, 3)}


if __name__ == '__main__':
    report=run(154,7)
    Path(__file__).with_name('seven-cores.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))
