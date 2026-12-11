"""Check the two indicated OEIS values by modular powering and integer triangles."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def verify(table=None):
    triangles = [(a, b, c) for c in range(1, 16) for b in range(1, c) for a in range(1, b)
                 if a*a + b*b == c*c]
    assert triangles == [(3, 4, 5), (6, 8, 10), (5, 12, 13), (9, 12, 15)]
    values = {}
    if table:
        for line in table.read_text(encoding='utf8').splitlines():
            if line.strip() and not line.lstrip().startswith('#'):
                index, value = map(int, line.split())
                values[index] = value
    rows = []
    for m in [3, 4]:
        p = 2**(2**m) + 1
        assert prime(p)
        index = sum(prime(n) for n in range(2, p + 1))
        powers = [pow(prod(t), (p - 1)//2, p) for t in triangles]
        assert powers == [1, 1, 1, p - 1]
        assert all(pow(prod(t), p - 1, p) == 1 for t in triangles)
        row = {'p': p, 'prime_index': index, 'half_order_powers': powers, 'least_hypotenuse': 15}
        if table:
            assert values[index] == 15
            row['oeis_bfile_value'] = values[index]
        rows.append(row)
    result = {'triangles_through_hypotenuse_15': [list(t) for t in triangles], 'rows': rows}
    if table:
        result['oeis_bfile_sha256'] = sha256(table.read_bytes()).hexdigest()
    return result


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--b-file', type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.b_file), indent=2))
