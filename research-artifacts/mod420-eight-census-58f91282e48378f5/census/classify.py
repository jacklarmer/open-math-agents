"""Classify the two disjoint branches by affine equivalence and audit every representative."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
from pathlib import Path

here=Path(__file__).resolve().parent
N=420
units=[u for u in range(N) if gcd(u,N)==1]
scales={d:[u for u in units if u*d%N==3] for d in range(N) if gcd(d,N)==3}
allrows={tuple(map(int,line.split(','))) for line in (here/'fixed-pair.csv').read_text().splitlines()}
members={A for A in allrows if gcd(N,*A)==1}
remaining=set(members)
records=[]
def image(A,u,a):
    return tuple(sorted(u*(x-a)%N for x in A))

while remaining:
    A=next(iter(remaining))
    normalized={image(A,u,a) for a in A for b in A for u in scales.get((b-a)%N,())}
    assert A in normalized and normalized<=remaining
    remaining.difference_update(normalized)
    full=Counter(image(A,u,a) for a in A for u in units)
    rep=min(full)
    stab=full[rep]
    assert all(v==stab for v in full.values()) and len(full)*stab==8*len(units)
    assert {k for k in full if 3 in k}==normalized
    records.append({'points':rep,'stabilizer':stab,'anchoredImages':len(full)})
gcd3=len(records)
others=json.loads((here.parent/'nonpivot/eight-census.json').read_bytes())
records+=others['representatives']
assert len(set(tuple(r['points']) for r in records))==len(records)
for i,r in enumerate(records):
    A=r['points']
    divisors={gcd(x-y,N) for x,y in combinations(A,2)}
    assert len(A)==8 and 0 in A and gcd(N,*A)==1 and 1 not in divisors and (3 in divisors)==(i<gcd3)
    for a in A:
        offsets=[x-a for x in A if x!=a]
        assert len({sum(s)%N for k in range(8) for s in combinations(offsets,k)})==128
record={'modulus':N,'fixedPairAll':len(allrows),'fixedPairGenerating':len(members),'withGcdThreePair':gcd3,
        'complementaryOrbits':others['orbitCount'],'orbits':len(records),
        'stabilizerHistogram':dict(sorted(Counter(r['stabilizer'] for r in records).items())),
        'zeroContaining':sum(r['anchoredImages'] for r in records),'subsetsEvaluated':len(records)*8*128,
        'inputSHA256':sha256((here/'fixed-pair.csv').read_bytes()).hexdigest(),
        'representatives':sorted(records,key=lambda r:tuple(r['points']))}
print({k:v for k,v in record.items() if k!='representatives'})
(here/'census.json').write_bytes(json.dumps(record,indent=2).encode('utf8')+b'\n')
