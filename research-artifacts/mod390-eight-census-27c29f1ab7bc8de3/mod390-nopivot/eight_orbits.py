"""Classify eight-point witnesses in the six normalized nonunit-mod-130 triples."""
from functools import reduce
from itertools import combinations
import json
from math import gcd
from operator import or_
from pathlib import Path

from measure import N, adj, full, nextrows, root, rot, seeds

triples = [(5,96),(5,226),(5,356),(15,106),(15,236),(15,366)]
units = [x for x in range(N) if gcd(x,N) == 1]

def canon(points):
    return min(tuple(sorted(u*(x-a)%N for x in points)) for a in points for u in units)

def signed(g,b):
    found = set()
    def go(rows,pool):
        if len(rows) == 8:
            found.add(tuple(sorted(a for a,_ in rows)))
            return
        while pool.bit_count() >= 8-len(rows):
            first = pool & -pool
            x = first.bit_length()-1
            pool ^= first
            more = nextrows(rows,x)
            if more is not None:
                reject = reduce(or_,(rot(mask,a) for a,mask in more),0)
                go(more,pool & adj[x] & ~reject)
    rows = seeds(g,b)
    go(rows,root(rows))
    return found

def positive(g,b=None):
    found = set()
    def compatible(x,y):
        return any((x-y)%p == 0 for p in (2,5,13))
    def shift(mask,d):
        d %= N
        return ((mask<<d)&full) | (mask>>(N-d))
    def from_center(points,a):
        vals=1
        for y in points:
            if y != a:
                moved=shift(vals,y-a)
                if moved & vals:
                    return None
                vals |= moved
        return vals
    def go(points,masks,candidates):
        if len(points)==8:
            found.add(tuple(sorted(points)))
            return
        for i,x in enumerate(candidates):
            if len(candidates)-i < 8-len(points):
                break
            new = from_center(points,x)
            if new is None:
                continue
            updated = []
            for a,m in zip(points,masks):
                extra = shift(m,x-a)
                if extra & m:
                    break
                updated.append(m|extra)
            else:
                rest = [y for y in candidates[i+1:] if compatible(x,y)]
                go(points+(x,),updated+[new],rest)
    points=(0,g) if b is None else (0,g,b)
    go(points,[from_center(points,a) for a in points],
       [x for x in range(N) if x not in points and all(compatible(x,y) for y in points)])
    return found

def verify(A):
    assert gcd(N,*A)==1 and all(gcd(x-y,130)>1 for x,y in combinations(A,2))
    for a in A:
        diffs=[x-a for x in A if x!=a]
        sums={sum(S)%N for k in range(8) for S in combinations(diffs,k)}
        assert len(sums)==128

orbits={}
counts={}
for g,b in triples:
    points=signed(g,b)
    assert points==positive(g,b)
    counts[f'{g},{b}']=len(points)
    for A in points:
        C=canon(A)
        if C not in orbits:
            verify(C)
            orbits[C]={}
        orbits[C][f'{g},{b}']=orbits[C].get(f'{g},{b}',0)+1
pair_counts={}
pair_orbits=set()
for g in (5,15):
    witnesses=positive(g)
    pair_counts[g]=len(witnesses)
    pair_orbits.update(canon(A) for A in witnesses)
assert pair_orbits==orbits.keys()
records=[]
for C in sorted(orbits):
    stabilizer=sum(tuple(sorted(u*(x-a)%N for x in C))==C for a in C for u in units)
    records.append({'points':C,'tripleCounts':orbits[C],'stabilizer':stabilizer,
                    'affineImages':N*len(units)//stabilizer})
total=sum(t['affineImages'] for t in records)
assert 8*total%N==0
receipt={'modulus':N,'size':8,'counts':counts,'pairCounts':pair_counts,'orbitCount':len(orbits),
         'allAffineImages':total,'setsContainingZero':8*total//N,'representatives':records}
Path(__file__).with_name('eight-orbits.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf8')
print(counts,pair_counts,'affine orbits',len(orbits),'affine images',total,'first witness',min(orbits))
