"""Independent affine classification by unit-scaled cyclic gap necklaces and incidence counts."""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations
import json
from math import gcd
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
MOD = 390
UNITS = [x for x in range(MOD) if gcd(x,MOD)==1]


def gaps(points):
    ans = [b-a for a,b in zip(points,points[1:])]+[points[0]+MOD-points[-1]]
    return tuple(ans)


def gap_necklace(points):
    seq = gaps(points)
    return min(seq[i:]+seq[:i] for i in range(len(points)))


def main():
    # Identifying all translations by their cyclic gap necklace avoids searching translations.
    data = subprocess.check_output([HERE/'eight.exe'])
    normalized = sorted(tuple(sorted(map(int,line.split()))) for line in data.splitlines())
    assert len(normalized)==len(set(normalized))
    flat = ''.join(','.join(map(str,s))+'\n' for s in normalized).encode('ascii')
    (HERE/'sets_sorted.csv').write_bytes(flat)
    by_necklace = defaultdict(list)
    for s in normalized: by_necklace[gap_necklace(s)].append(s)
    keys = {}
    counts = Counter()
    members = defaultdict(list)
    for neck, ss in by_necklace.items():
        if neck not in keys:
            representative = ss[0]
            all_images = [gap_necklace(sorted(x*u%MOD for x in representative)) for u in UNITS]
            key = min(all_images)
            for nextneck in all_images: keys[nextneck] = key
        key = keys[neck]
        counts[key] += len(ss)
        members[key] += ss
    details=[]
    for key in sorted(counts):
        s=min(members[key])
        n=len(s)
        neck=gap_necklace(s)
        translation_stabilizer = sum(neck==neck[i:]+neck[:i] for i in range(n))
        fixing_units = sum(gap_necklace(sorted(x*u%MOD for x in s))==neck for u in UNITS)
        stabilizer=translation_stabilizer*fixing_units
        pairs=sum(gcd(x-y,MOD)==3 for x,y in permutations(s,2))
        # Each ordered pair whose difference has gcd 3 is carried to (0,3)
        # in exactly phi(390)/phi(130) = 2 different affine transformations.
        assert 2*pairs == counts[key]*stabilizer
        orbit = MOD*len(UNITS)//stabilizer
        assert n*orbit%MOD==0
        details.append({'normalizedRepresentative':s,'necklace':key,'stabilizer':stabilizer,
                        'orderedGcd3Pairs':pairs,'withZeroAndThree':counts[key],
                        'withZero':n*orbit//MOD,'orbit':orbit})
    summary={'normalizedSets':len(normalized),'numberAffineOrbits':len(details),
             'allAffineImages':sum(d['orbit'] for d in details),
             'imagesWithZero':sum(d['withZero'] for d in details),
             'normalizedSHA256':sha256(flat).hexdigest(),
             'stabilizerSizes':dict(sorted(Counter(d['stabilizer'] for d in details).items())),
             'orbitCountsByOrderedGcd3Pairs':dict(sorted(Counter(d['orderedGcd3Pairs'] for d in details).items()))}
    (HERE/'gap_census.json').write_text(json.dumps(dict(summary,orbits=details),indent=2)+'\n',encoding='utf8')
    print(json.dumps(summary))


if __name__=='__main__':
    main()
