"""Cross-check both enumerations and compare all widths with small factorials."""
import json
from hashlib import sha256
from pathlib import Path
from math import factorial
import subprocess

here = Path(__file__).resolve().parent


def compare(label):
    first = (here / f'windows-{label}.txt').read_text().splitlines()
    second = (here / f'verify-{label}.txt').read_text().splitlines()
    first_rows = [row for row in first if row.startswith('w ')]
    second_rows = [row for row in second if row.startswith('w ')]
    assert first_rows == second_rows
    totals = list(map(int, first[-1].split()[2:]))
    assert totals[3:] == [int(s.split()[2]) for s in second if s.startswith('count ')]
    rows = [(int(s.split()[1]), int(s.split()[2])) for s in first_rows]
    assert all(totals[k-1] == sum(w >= k for _, w in rows) for k in range(5,15))
    assert [int(v) for v in next(s for s in first if s.startswith('c 1000000 ')).split()[3:7]] == [11205,907,77,4]
    return {'nMax': int(first[-1].split()[1]), 'countsByWidthStartingAtOne': totals,
            'witnessesAtWidthEight': [n for n,w in rows if w >= 8],
            'widthFiveOrLargerRows': len(rows),
            'witnessRowsSha256': sha256(('\n'.join(first_rows)+'\n').encode()).hexdigest()}


def direct():
    fs = [factorial(i) for i in range(3001)]
    exact = [sum(fs[2*n] % fs[n+k]**2 == 0 for n in range(1,1501)) for k in range(1,15)]
    from os import name
    exe = here / ('windows.exe' if name == 'nt' else 'windows')
    result = subprocess.check_output([exe, '1500'],text=True).splitlines()[-1]
    assert list(map(int,result.split()[2:])) == exact
    return exact


if __name__ == '__main__':
    audit = {'directFactorialThrough1500':direct(), 'scans':[compare(x) for x in ('50m','500m')]}
    text = json.dumps(audit,indent=2)+'\n'
    (here/'audit.json').write_text(text,encoding='utf8')
    print(text)
