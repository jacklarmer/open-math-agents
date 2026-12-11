"""Classify generating eight-sets in the complementary modulus-420 branch."""
from itertools import combinations
import json
from math import gcd
from pathlib import Path
from scan420 import N, seeds, signed, positive

units=[u for u in range(N) if gcd(u,N)==1]
lookup={}
def canonical(A):
    if A not in lookup:
        for_anchor={(tuple(sorted(u*(x-a)%N for x in A))) for a in A for u in units}
        rep=min(for_anchor)
        for row in for_anchor:
            lookup[row]=rep
    return lookup[A]

def collect(roots):
    counts=[]
    reps=set()
    for seed in roots:
        A=signed(seed,8)
        B=positive(seed,8)
        assert A==B
        eligible=[row for row in A if gcd(N,*row)==1]
        reps.update(canonical(row) for row in eligible)
        counts.append({'anchor':seed,'all':len(A),'generating':len(eligible)})
    return counts,reps

triples,first=collect(seeds)
pairs,second=collect([(0,5),(0,15)])
assert first==second
records=[]
for A in sorted(first):
    assert len(A)==8 and 0 in A and gcd(N,*A)==1 and all(gcd(x-y,140)>1 for x,y in combinations(A,2))
    for a in A:
        ds=[x-a for x in A if x!=a]
        assert len({sum(S)%N for k in range(8) for S in combinations(ds,k)})==128
    stab=sum(tuple(sorted(u*(x-a)%N for x in A))==A for a in A for u in units)
    records.append({'points':A,'stabilizer':stab,'anchoredImages':8*len(units)//stab})
out={'modulus':N,'regime':'all differences nonunit mod140','tripleCounts':triples,'pairCounts':pairs,
     'orbitCount':len(records),'zeroContaining':sum(r['anchoredImages'] for r in records),
     'ordinarySubsetsChecked':len(records)*8*128,'representatives':records}
Path(__file__).with_name('eight-census.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print(triples,pairs,'orbits',out['orbitCount'],'through zero',out['zeroContaining'],flush=True)
