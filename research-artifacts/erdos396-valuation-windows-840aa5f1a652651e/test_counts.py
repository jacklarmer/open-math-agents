"""Compare the block count with direct point-by-point tests and time one fixed workload."""

from hashlib import sha256
import json
from math import comb
from pathlib import Path
from time import perf_counter

from count_windows import central_valuation, count_window


def validate():
    comparisons = exact = 0
    for p in (3, 5, 7, 11):
        for width in range(4):
            for prefix in (0, 1, 2, p // 2, p - 1, p, p*p//2):
                lower = prefix * p**width
                units = [n for n in range(lower, lower + p**width) if n % p]
                valuations = [central_valuation(n, p) for n in units]
                for e in range(9):
                    observed = count_window(p, e, width, prefix)
                    assert observed == sum(v >= e for v in valuations)
                    if lower + p**width <= 500:
                        assert observed == sum(comb(2*n, n) % p**e == 0 for n in units)
                        exact += 1
                    comparisons += 1
    return comparisons, exact


if __name__ == '__main__':
    comparisons, exact = validate()
    p, e, width, prefix = 5, 5, 8, 12
    lower = prefix*p**width
    then = perf_counter()
    direct = sum(n % p != 0 and central_valuation(n, p) >= e
                 for n in range(lower, lower + p**width))
    seconds = perf_counter() - then
    then = perf_counter()
    fast = count_window(p, e, width, prefix)
    fast_seconds = perf_counter() - then
    assert fast == direct
    folder = Path(__file__).resolve().parent
    result = {'comparisons': comparisons, 'exactIntegerComparisons': exact,
              'p': p, 'exponent': e, 'width': width, 'prefix': prefix, 'integers': p**width,
              'qualifyingUnits': fast, 'directSeconds': seconds, 'blockSeconds': fast_seconds,
              'sourceSHA256': sha256((folder/'count_windows.py').read_bytes()).hexdigest()}
    output = json.dumps(result, indent=2) + '\n'
    (folder/'count-check.json').write_text(output, encoding='utf8')
    print(output)
