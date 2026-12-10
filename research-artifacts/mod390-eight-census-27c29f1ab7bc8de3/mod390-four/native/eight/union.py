"""Independently assemble the two disjoint generating, nonunit branches."""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json

here = Path(__file__).resolve().parent
pivot_file = here/'full-receipt.json'
complement_file = here.parents[2]/'mod390-nopivot'/'eight-orbits.json'
pivot = json.loads(pivot_file.read_text(encoding='utf8'))
other = json.loads(complement_file.read_text(encoding='utf8'))
n = 390
units = [u for u in range(n) if gcd(u,n)==1]
order = len(units)*n
groups = [[tuple(x['canonical']) for x in pivot['orbits']],
          [tuple(x['points']) for x in other['representatives']]]
assert not (set(groups[0]) & set(groups[1]))
histogram = Counter()
all_zero = set()
sizes = []
for branch,representatives in enumerate(groups):
    start = len(all_zero)
    for A in representatives:
        assert len(A)==len(set(A))==8 and 0 in A and gcd(n,*A)==1
        gcds={gcd(b-a,n) for a,b in combinations(A,2)}
        assert 1 not in gcds and ((3 in gcds)==(branch==0))
        orbit = Counter(tuple(sorted((u*(x-a))%n for x in A)) for a in A for u in units)
        assert min(orbit)==A and len(set(orbit.values()))==1
        stabilizer = orbit[A]
        histogram[stabilizer]+=1
        for B in orbit:
            # Injectively encode eight base-390 digits within 72 bits.
            code=0
            for x in B:
                code=code*n+x
            assert code not in all_zero
            all_zero.add(code)
    sizes.append(len(all_zero)-start)
assert sizes==[pivot['imagesContainingZero'],other['setsContainingZero']]
assert sum((order//s)*freq for s,freq in histogram.items())==len(all_zero)*n//8
result = {
    'checkedUtc':datetime.now(timezone.utc).isoformat(),
    'scope':'Generating eight-point sets modulo 390 with every pair difference a nonunit and injective centered sums at each anchor',
    'gcdThreePairOrbitCount':len(groups[0]), 'noGcdThreePairOrbitCount':len(groups[1]),
    'orbitCount':sum(histogram.values()), 'stabilizerHistogram':dict(histogram),
    'totalAffineImages':sum((order//s)*freq for s,freq in histogram.items()),
    'imagesContainingZero':len(all_zero), 'imagesContainingZeroByBranch':sizes,
    'inputSHA256':{p.name:sha256(p.read_bytes()).hexdigest() for p in [pivot_file,complement_file]},
    'sourceSHA256':sha256(Path(__file__).read_bytes()).hexdigest(),
}
(here/'union-receipt.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
print(json.dumps(result))
