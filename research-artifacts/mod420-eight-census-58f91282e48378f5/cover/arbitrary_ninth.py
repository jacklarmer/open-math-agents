"""Check arbitrary ninth residues against every old center of each eight-set."""

from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys
from anchor_cover import masks, positive_sums


def main(census_file, output_file):
    raw = census_file.read_bytes()
    data = json.loads(raw)
    n = data['modulus']
    full = (1 << n)-1
    histogram = Counter()
    exceptions = []
    for row in data['representatives']:
        a = row['points']
        old = tuple(masks(a,n))
        # To saturate all residues a signed subset sum suffices, including at the eight existing points.
        single = next((i for i,c in enumerate(old) if c==full), None)
        if single is None:
            from functools import reduce
            from operator import or_
            maximum = reduce(or_, old)
            chosen = next(ix for k in range(1,9) for ix in combinations(range(8),k)
                          if reduce(or_, (old[i] for i in ix))==maximum)
            exceptions.append(dict(points=a, centers=[a[i] for i in chosen],
                                   coveredByEach=[m.bit_count() for m in old],
                                   uncovered=[y for y in range(n) if not maximum>>y&1]))
        else:
            maximum = full
            chosen = (single,)
        histogram[len(chosen)] += 1
        for i in chosen:
            d = positive_sums((p-a[i] for p in a if p!=a[i]),n)
            assert len(d)==128
            # Rotate positive subsets over each positive sum for an independent difference-set check.
            inverse = sum(1<<((-s)%n) for s in d)
            other = 0
            for s in d:
                off = (s+a[i])%n
                other |= ((inverse << off) & full) | (inverse >> (n-off))
            assert old[i] == other
        # Directly test the new center if some points escape the old centers.
        for y in range(n) if maximum!=full else ():
            if not maximum>>y&1 and y not in a:
                exceptions[-1].setdefault('newCenterDistinctSubsetSums', {})[y] = len(positive_sums((p-y for p in a),n))

    result = dict(modulus=n,inputSHA256=sha256(raw).hexdigest(),representatives=sum(histogram.values()),
                  centerCounts=histogram, nonsaturated=exceptions)
    output_file.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print(json.dumps(result,separators=(',',':')))


if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
