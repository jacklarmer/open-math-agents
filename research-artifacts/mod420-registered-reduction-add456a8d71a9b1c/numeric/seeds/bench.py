"""Census all centered-unique normalized 420 sets containing an outsider."""
import json
import subprocess
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
from time import perf_counter


HERE = Path(__file__).resolve().parent
N = 420


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n', encoding='utf8')


def check_witness(points):
    assert len(points) == len(set(points)) == 9
    assert all(gcd(a - b, N) > 1 for a, b in combinations(points, 2))
    for center in points:
        differences = [x-center for x in points if x != center]
        values = [sum(s) % N for k in range(9) for s in combinations(differences, k)]
        assert len(set(values)) == 256


def main():
    start = perf_counter()
    units = [u for u in range(N) if gcd(u, N) == 1]
    group = [(u,t) for t in (0,3) for u in units if {t, (3*u+t) % N} == {0,3}]
    outsiders = {b for b in range(N) if b%3 and gcd(b,N)>1 and gcd(b-3,N)>1}
    orbits = sorted({tuple(sorted({(u*b+t) % N for u,t in group})) for b in outsiders})
    assert len(orbits) == 22 and all(len(o) == 4 for o in orbits)
    assert Counter(b for o in orbits for b in o) == Counter(outsiders)
    report = {
        'modulus':N, 'anchors':[0,3], 'stabilizer':group, 'eligibleOutsiders':len(outsiders),
        'orbits':orbits, 'targetCardinalities':list(range(4,10)),
        'scope':'All internally centered-unique sets containing 0 and 3, containing at least one outsider modulo 3, and with only nonunit pair differences.',
        'method':'Fix an outsider seed, choose the other points in increasing representative order. At each old and new anchor reject overlapping positive subset sums. Each per-seed count includes sets whose other points precede that seed.',
        'sourceSHA256':{p.name:file_hash(p) for p in [HERE/'triples.c', Path(__file__)]},
        'executableSHA256':file_hash(HERE/'triples.exe'), 'branches':[],
    }
    branches = report['branches']
    expanded = set()
    for orbit in orbits:
        b = orbit[0]
        tick = perf_counter()
        run = subprocess.run([HERE/'triples.exe', str(b)], capture_output=True, text=True, check=True)
        lines = run.stdout.splitlines()
        row = json.loads(lines[-1])
        assert row['b'] == b and row['tripleUnique'] == 1
        witnesses = []
        for line in lines[:-1]:
            label, *fields = line.split()
            assert label == 'survivor'
            points = tuple(map(int, fields))
            assert points[:3] == (0,3,b)
            check_witness(points)
            witnesses.append(sorted(points))
            for u,t in group:
                expanded.add(tuple(sorted((u*x+t) % N for x in points)))
        assert len(witnesses) == sum(row['acceptedByOutsiders'][-1])
        row.update(orbit=orbit, witnesses=witnesses, accepted=list(map(sum,row['acceptedByOutsiders'])),
                   seconds=round(perf_counter()-tick, 3))
        branches.append(row)
        save(HERE/f'seed-{b:03}.json', row)
        print(b, 'eight', row['accepted'][-2], 'nine', len(witnesses), 'seconds', row['seconds'], flush=True)

    counts = {}
    for i, size in enumerate(range(4,10)):
        counts[size] = {}
        for k in range(1, size-1):
            incidences = sum(len(row['orbit'])*row['acceptedByOutsiders'][i][k] for row in branches)
            assert incidences % k == 0
            counts[size][k] = incidences // k
    assert sum(counts[9].values()) == len(expanded)
    independent_path = HERE.parent/'outsiders.json'
    independent = json.loads(independent_path.read_text(encoding='utf8'))
    assert sorted(outsiders) == independent['outsiderPool']
    for size in range(4,10):
        assert counts[size][size-2] == independent['countsByOutsiderCount'].get(str(size-2),0)
    report.update(normalizedCountsBySizeAndOutsiders=counts,
                  normalizedNinePointWitnesses=sorted(expanded),
                  independentAllOutsiderCrossCheck=file_hash(independent_path),
                  totalSeconds=round(perf_counter()-start,3),
                  checkedUtc=datetime.now(timezone.utc).isoformat())
    save(HERE/'receipt.json', report)
    print('normalized 9-point sets',len(expanded), 'counts', counts, flush=True)


if __name__ == '__main__':
    main()
