"""Find how many old centers suffice to reject every compatible ninth point."""

import argparse
from collections import Counter
from functools import reduce
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
from operator import and_, or_
from pathlib import Path


def masks(points, modulus):
    full = (1 << modulus) - 1

    def shift(bits, k):
        k %= modulus
        return ((bits << k) & full) | (bits >> (modulus - k))

    for a in points:
        sums = 1
        for b in points:
            if b != a:
                k = b - a
                # Differences of two ordinary subset sums take values -1, 0, 1.
                sums |= shift(sums, k) | shift(sums, -k)
        yield shift(sums, a)


def positive_sums(terms, modulus):
    sums = {0}
    for d in terms:
        sums |= {(s + d) % modulus for s in sums}
    return sums


def inspect(census, out):
    raw = census.read_bytes()
    data = json.loads(raw)
    n = data['modulus']
    affine = [sum(1 << y for y in range(n) if gcd(y-x, n) > 1) for x in range(n)]
    hist = Counter()
    total_candidates = total_old = total_new = old_tests = 0
    examples = []
    exceptional = []
    center_zero_complete = full_residue_center = 0
    for record in data['representatives']:
        points = tuple(record['points'])
        candidates = reduce(and_, (affine[x] for x in points)) & ~sum(1 << x for x in points)
        all_masks = tuple(masks(points, n))
        full_residue_center += int(max(s.bit_count() for s in all_masks) == n)
        covers = tuple(s & candidates for s in all_masks)
        center_zero_complete += int(covers[points.index(0)] == candidates)
        old = reduce(or_, covers)
        total_candidates += candidates.bit_count()
        total_old += old.bit_count()
        indices = next(ids for k in range(len(covers)+1) for ids in combinations(range(len(covers)), k)
                       if reduce(or_, (covers[i] for i in ids), 0) == old)
        hist[len(indices)] += 1
        if len(indices) > 1:
            exceptional.append(dict(points=points, centers=[points[i] for i in indices],
                                    candidates=candidates.bit_count(), counts=[c.bit_count() for c in covers]))
        old_tests += len(indices) * candidates.bit_count()
        # Re-derive the selected old-center cover independently using only positive subsets.
        verified = 0
        for i in indices:
            a = points[i]
            sums = positive_sums((b-a for b in points if b!=a), n)
            assert len(sums)==128
            diffs = {(s-t+a) % n for s in sums for t in sums}
            covered = sum(1 << d for d in diffs) & candidates
            assert covered==covers[i]
            verified |= covered
        assert verified == old
        rest = candidates & ~old
        total_new += rest.bit_count()
        while rest:
            bit = rest & -rest
            rest ^= bit
            y = bit.bit_length()-1
            assert len(positive_sums((b-y for b in points), n)) < 256, (points,y)
            if len(examples) < 4:
                examples.append([points,y])
    result = dict(modulus=n, sourceFile=census.name, inputSHA256=sha256(raw).hexdigest(),
                  orbitCount=sum(hist.values()), compatibleExtensions=total_candidates,
                  rejectedAtOldCenter=total_old, requiresNewCenter=total_new,
                  minimumOldCentersToCoverAllOldDetectable=dict(sorted(hist.items())),
                  newCenterExamples=examples, multipleCenterRepresentatives=exceptional,
                  centerZeroComplete=center_zero_complete, someCenterCoversAllResidues=full_residue_center,
                  oldCenterTestsUpperBound=old_tests,
                  allOldCentersTests=8*total_candidates)
    out.write_text(json.dumps(result, indent=2)+'\n',encoding='utf8')
    print(json.dumps(result, separators=(',', ':')))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('census', type=Path)
    parser.add_argument('out', type=Path)
    args=parser.parse_args()
    inspect(args.census, args.out)
