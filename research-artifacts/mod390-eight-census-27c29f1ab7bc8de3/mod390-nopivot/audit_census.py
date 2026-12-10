"""Audit each canonical row of the joined eight-point census with explicit subset sums."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
from pathlib import Path

here = Path(__file__).resolve().parent
branch = here.parent/'mod390-four/native/eight'
gcd3 = json.loads((branch/'full-receipt.json').read_bytes())
other = json.loads((here/'eight-orbits.json').read_bytes())
union = json.loads((branch/'union-receipt.json').read_bytes())
classes = [tuple(r['canonical']) for r in gcd3['orbits']] + [tuple(r['points']) for r in other['representatives']]
units = [u for u in range(390) if gcd(390,u) == 1]
counts = Counter()
total = 0
assert len(classes) == len(set(classes)) == 497
for i,A in enumerate(classes):
    assert len(A) == 8 and 0 in A and gcd(390,*A) == 1 and len(set(A))==8
    gcds = {gcd(y-x,390) for x,y in combinations(A,2)}
    assert 1 not in gcds and (3 in gcds) == (i < len(gcd3['orbits']))
    for a in A:
        offsets = [x-a for x in A if x != a]
        sums = {sum(S)%390 for k in range(8) for S in combinations(offsets,k)}
        assert len(sums) == 128
        counts['anchors'] += 1
    # The group elements mapping an anchored set to another containing 0
    # consist exactly of a choice of inverse image of zero and a unit.
    normalized = {tuple(sorted(u*(x-z)%390 for x in A)) for z in A for u in units}
    assert min(normalized) == A and len(normalized)==8*len(units)
    total += len(normalized)
assert total == union['imagesContainingZero']
receipt = {'orbits':len(classes),'zeroContainingSets':total,'distinctAnchorChecks':counts['anchors'],
           'ordinarySubsetsEvaluated':128*counts['anchors'],'zeroContainingImagesPerClass':8*len(units),
           'inputs':{p.name:sha256(p.read_bytes()).hexdigest() for p in
                     (branch/'full-receipt.json',here/'eight-orbits.json',branch/'union-receipt.json')}}
(here/'eight-census-audit.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf8')
print(json.dumps(receipt))
