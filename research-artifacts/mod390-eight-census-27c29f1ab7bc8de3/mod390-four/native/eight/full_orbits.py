"""Canonically classify eight-point generators having a gcd-three pair."""
from collections import Counter, defaultdict
from datetime import datetime, timezone
from hashlib import sha256
from math import gcd
from pathlib import Path
from subprocess import run
from time import perf_counter
import json

started = perf_counter()
here = Path(__file__).resolve().parent
previous = json.loads((here/'receipt.json').read_text(encoding='utf8'))
enumeration = run([here/'eight.exe'], check=True, capture_output=True).stdout
assert sha256(enumeration).hexdigest() == previous['enumerationSHA256']
members = {tuple(sorted(map(int,line.split()))) for line in enumeration.splitlines()}
mod = 390
units = [u for u in range(mod) if gcd(u,mod)==1]
order = len(units)*mod

def zero_image_multiplicities(A):
    images = Counter()
    for u in units:
        scaled = [(u*x)%mod for x in A]
        for t in scaled:
            image = tuple(sorted((x-t)%mod for x in scaled))
            images[image] += 1
    return images

classes = defaultdict(set)
sizes = {}
for A in members:
    assert gcd(mod,*A)==1
    images = zero_image_multiplicities(A)
    canonical = min(images)
    stabilizer = images[A]
    assert set(images.values())=={stabilizer}
    assert len(images)*stabilizer==8*len(units)
    normalized = {B for B in images if 3 in B}
    assert A in normalized and normalized.issubset(members)
    if canonical in sizes:
        assert sizes[canonical]==(stabilizer,len(images),len(normalized))
    sizes[canonical]=(stabilizer,len(images),len(normalized))
    classes[canonical].add(A)

assert all(len(A)==sizes[canonical][2] for canonical,A in classes.items())
stabs=Counter(stab for stab,_,_ in sizes.values())
full_images=sum(order//stab for stab,_,_ in sizes.values())
with_zero=sum(nzero for _,nzero,_ in sizes.values())
assert full_images*8==with_zero*mod
rows=[{'canonical':list(B), 'stabilizer':stab,'fullOrbitSize':order//stab,
       'containingZero':nzero,'containingZeroAndThree':npair}
      for B,(stab,nzero,npair) in sorted(sizes.items())]
record={'checkedUtc':datetime.now(timezone.utc).isoformat(),
        'seconds':round(perf_counter()-started,3),
        'modulus':mod,'affineGroupOrder':order,'unitCount':len(units),
        'normalizedSets':len(members),'classesWithGcdThreePair':len(classes),
        'stabilizerHistogram':dict(sorted(stabs.items())),
        'fullOrbitSizeHistogram':dict(sorted(Counter(x['fullOrbitSize'] for x in rows).items())),
        'totalAffineImages':full_images,'imagesContainingZero':with_zero,
        'points':'eight residues with pairwise nonunit differences and internal centered subset-sum injectivity',
        'sourceSHA256':sha256(Path(__file__).read_bytes()).hexdigest(),
        'enumerationSHA256':sha256(enumeration).hexdigest(),'orbits':rows}
(here/'full-receipt.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
print(json.dumps({k:v for k,v in record.items() if k!='orbits'}),flush=True)
