"""Necessary conditions on the six-point multiple-of-three part modulo 110."""
from collections import Counter
from itertools import combinations
from math import gcd
from time import monotonic
import sys


N = 110
FULL = (1 << N)-1
FILTERS = {(110,1), (30,2), (55,2), (15,3), (22,3), (11,4), (6,5), (10,6), (33,4), (66,3)}
OUTSIDERS = [i for i in range(330) if i % 3]
RAW = '--all-six-sets' in sys.argv
CROSS = [sum(1 << i for i in OUTSIDERS if gcd(3*a-i,330) != 1) for a in range(N)]


def rot(s,d):
    d %= N
    return ((s << d) & FULL) | (s >> (N-d))


def signed(s,d):
    return s | rot(s,d) | rot(s,-d)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def grow(xs, masks, pool, cross, stats):
    if len(xs) == 6:
        stats['six'] += 1
        if '--detail' in sys.argv:
            union = 0
            for j, m in enumerate(masks):
                union |= m
                if union == FULL:
                    stats['first_full_'+str(j+1)] += 1
                    break
            if any(m == FULL for m in masks):
                stats['some_single'] += 1
            if ((masks[0] | masks[1]) != FULL and
                    '--example' in sys.argv and not stats['pair_example']):
                print('first two leave gaps', xs, [m.bit_count() for m in masks])
                stats['pair_example'] += 1
        union = 0
        for m in masks:
            union |= m
        missing = FULL ^ union
        if not missing:
            stats['full'] += 1
            return
        admissible = list(bits(cross))
        stats['missing'] += 1
        candidates = {v:set() for v in admissible}
        for u,v in combinations(admissible,2):
            if gcd(u-v,330) == 1 or (u-v)%110 == 0:
                continue
            if (u-v)%3 == 0 and not (missing >> (((u-v)//3)%110) & 1):
                continue
            candidates[u].add(v)
            candidates[v].add(u)
        triangles = sum(bool(candidates[u] & candidates[v]) for u,v in combinations(admissible,2)
                        if v in candidates[u])
        if triangles:
            stats['some_triple'] += 1
        return
    while pool.bit_count() >= 6-len(xs):
        b = (pool & -pool).bit_length()-1
        pool ^= 1 << b
        remaining = cross & CROSS[b]
        if not RAW and remaining.bit_count() < 3:
            continue
        bigger = xs+(b,)
        if not RAW and (sum(x%2==0 for x in bigger)>4 or any(
            sum(3*(a-b)%d==0 for a in bigger)>cap for d,cap in FILTERS)):
            continue
        new = []
        row = 1
        tail = pool
        for a, m in zip(xs,masks):
            delta = (a-b)%N
            if row >> delta & 1:
                break
            row = signed(row,delta)
            n = signed(m,b-a)
            new.append(n)
            tail &= ~rot(n,a)
        else:
            grow(bigger,new+[row],tail & ~rot(row,b),remaining,stats)


if __name__ == '__main__':
    tic = monotonic()
    m = signed(1,1)
    stats = Counter()
    grow((0,1),[m,m],FULL & ~(rot(m,0)|rot(m,1)),CROSS[0]&CROSS[1],stats)
    print(dict(stats),round(monotonic()-tic,2))
