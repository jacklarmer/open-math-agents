"""Count eight-point sets and orbits of the full unordered-pair stabilizer."""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
from pathlib import Path
from subprocess import run
from time import perf_counter

here = Path(__file__).resolve().parent
started = perf_counter()
enumeration = run([here/'eight.exe'], check=True, capture_output=True)
members = {tuple(sorted(map(int, line.split()))) for line in enumeration.stdout.splitlines()}
assert len(enumeration.stdout.splitlines()) == len(members)

mod = 390
group = [(u,t) for u in range(mod) if gcd(u,mod)==1 for t in [0,3]
         if {t,(3*u+t)%mod} == {0,3}]

def image(points, u, t):
    return tuple(sorted((u*x+t)%mod for x in points))

def outside(points):
    return sum(x%3!=0 for x in points)

counts = Counter(map(outside,members))
orbits = Counter()
sizes = [Counter() for k in range(7)]
fixed = {g:Counter() for g in group}
for points in sorted(members):
    assert len(set(points))==8 and 0 in points and 3 in points
    assert all(gcd(a-b,mod)>1 for a,b in combinations(points,2))
    for a in points:
        values = [0]
        for b in points:
            if b!=a:
                values += [(v+b-a)%mod for v in values]
        assert len(set(values)) == 128
    k = outside(points)
    orbit = set()
    for g in group:
        mapped = image(points,*g)
        assert mapped in members and outside(mapped)==k
        if mapped==points:
            fixed[g][k] += 1
        orbit.add(mapped)
    if points==min(orbit):
        orbits[k] += 1
        sizes[k][len(orbit)] += 1
for k in range(7):
    assert counts[k]==sum(s*n for s,n in sizes[k].items())
    assert len(group)*orbits[k]==sum(c[k] for c in fixed.values())

result = {
    'checkedUtc':datetime.now(timezone.utc).isoformat(),
    'seconds':round(perf_counter()-started,3),
    'modulus':mod, 'cardinality':8, 'anchors':[0,3],
    'assumptions':['pairwise nonunit differences','injective centered subset-sums at every anchor'],
    'outsiderCounts':list(range(7)),
    'stabilizer':[list(g) for g in group],
    'setCount':len(members), 'orbitCount':sum(orbits.values()),
    'setsByOutsiders':[counts[k] for k in range(7)],
    'orbitsByOutsiders':[orbits[k] for k in range(7)],
    'orbitSizeHistogramByOutsiders':[dict(sorted(c.items())) for c in sizes],
    'fixedSetsByGroupElementAndOutsiders':[{'element':list(g),'fixed':[fixed[g][k] for k in range(7)]} for g in group],
    'enumerationSHA256':sha256(enumeration.stdout).hexdigest(),
    'fileSHA256':{f.name:sha256(f.read_bytes()).hexdigest() for f in [here/'eight.c', here.parent/'search.c', here/'orbits.py']},
}
(here/'receipt.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
print(json.dumps(result))
