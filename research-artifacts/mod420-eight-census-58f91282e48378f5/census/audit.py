"""Verify affine classes via cyclic gap necklaces, independently of the classifier."""
from collections import Counter
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

here=Path(__file__).resolve().parent
data=json.loads((here/'census.json').read_bytes())
N=420
U=[u for u in range(N) if gcd(N,u)==1]
def necklace(points):
    a=sorted(points)
    gaps=[(y-x)%N for x,y in zip(a,a[1:]+a[:1])]
    rotations=[tuple(gaps[k:]+gaps[:k]) for k in range(len(gaps))]
    return min(rotations),rotations.count(tuple(gaps))

keys=set()
stabilizers=Counter()
anchors=Counter()
represented=0
for row in data['representatives']:
    A=row['points']
    gaps,fixed_rotations=necklace(A)
    by_unit=Counter(necklace([(u*x)%N for x in A])[0] for u in U)
    key=min(by_unit)
    assert key not in keys
    keys.add(key)
    order=by_unit[gaps]*fixed_rotations
    assert order==row['stabilizer'] and len(A)*len(U)//order==row['anchoredImages']
    stabilizers[order]+=1
    represented+=row['anchoredImages']
    differences=Counter(gcd(x-y,N) for x in A for y in A if x!=y)
    for g in ((3,) if differences[3] else (5,15)):
        maps=sum(u*g%N==g for u in U)
        occurrences=differences[g]*maps
        assert occurrences%order==0
        anchors[g]+=occurrences//order

complement=json.loads((here.parent/'nonpivot/eight-census.json').read_bytes())
expected={row['anchor'][1]:row['generating'] for row in complement['pairCounts']}
expected[3]=data['fixedPairGenerating']
assert {g:anchors[g] for g in expected}==expected
assert sum((N*len(U)//r['stabilizer']) for r in data['representatives'])==represented*N//8
assert represented*N%8==0
assert represented==data['zeroContaining']
assert len(keys)==data['orbits']
canonical_bytes=json.dumps(data,indent=2).encode()+b'\n'
audit={'orbitCount':len(keys),'stabilizers':dict(stabilizers),'fixedNormalizedPairs':dict(anchors),
       'setsContainingZero':represented,'allAffineImages':represented*N//8,'censusLF_SHA256':sha256(canonical_bytes).hexdigest()}
print(audit)
(here/'necklace-audit.json').write_bytes(json.dumps(audit,indent=2).encode('utf8')+b'\n')
