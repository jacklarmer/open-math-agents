"""Export the complete pair-anchored eight-set census as reproducible gzip JSONL."""
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import subprocess
from time import perf_counter


HERE = Path(__file__).resolve().parent
N = 462


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def ordinary_sums(points):
    for anchor in points:
        reached = {0}
        for x in points:
            if x != anchor:
                add = (x - anchor) % N
                reached |= {(t+add) % N for t in reached}
        assert len(reached) == 128, (points, anchor)


def main():
    start = perf_counter()
    result = subprocess.run([HERE/'export.exe'], capture_output=True, check=True)
    rows = sorted(tuple(sorted(map(int, line.split()))) for line in result.stdout.splitlines())
    assert rows == sorted(set(rows))
    counts = Counter()
    incidences = Counter()
    for row in rows:
        assert len(row) == len(set(row)) == 8 and 0 in row and 3 in row
        assert all(0 <= x < N for x in row)
        assert all(gcd(x-y, N) > 1 for x,y in combinations(row, 2))
        ordinary_sums(row)
        k = sum(x % 3 != 0 for x in row)
        counts[k] += 1
        for x in row:
            if x % 3:
                incidences[x,k] += 1
    reference = HERE.parent/'receipt.json'
    report = json.loads(reference.read_bytes())
    for branch in report['branches']:
        for x in branch['orbit']:
            assert [incidences[x,k] for k in range(8)] == branch['acceptedByOutsiders'][-2]
    assert {str(k):counts[k] for k in range(1,7)} == report['normalizedCountsBySizeAndOutsiders']['8']
    assert counts[0] == 0
    raw = b''.join(json.dumps(row, separators=(',',':')).encode('ascii') + b'\n' for row in rows)
    dest = HERE/'normalized-eight.jsonl.gz'
    dest.write_bytes(gzip.compress(raw, compresslevel=9, mtime=0))
    assert gzip.decompress(dest.read_bytes()) == raw
    receipt = {
        'modulus':N, 'anchors':[0,3], 'normalizedSets':len(rows),
        'normalizedByOutsiders':{k:counts[k] for k in range(7)},
        'generatingSets':sum(gcd(N, *s)==1 for s in rows),
        'coverage':'Direct increasing six-point completion of {0,3} over all compatible points. No generation, outsider or subgroup restrictions.',
        'validation':{'centersChecked':len(rows)*8, 'distinctCenteredSubsetSumsChecked':len(rows)*8*128,
                      'crossCheckedSeedOrbitMembers':68, 'seedCensusSHA256':digest(reference)},
        'archive':dest.name, 'format':'gzip of JSON Lines; each line is a sorted integer array, one eight-set, in lexicographic row order.',
        'uncompressedSHA256':sha256(raw).hexdigest(), 'archiveSHA256':digest(dest),
        'sourceSHA256':{str(p.name):digest(p) for p in [HERE/'export.c', HERE.parent/'triples.c', Path(__file__)]},
        'seconds':round(perf_counter()-start,3),
    }
    (HERE/'receipt.json').write_text(json.dumps(receipt, indent=2)+'\n',encoding='utf8')
    print(json.dumps(receipt), flush=True)


if __name__ == '__main__':
    main()
