"""Cross-check every reported failure and the proposed conditional count at these pairs."""

from bisect import bisect_left
import json
from pathlib import Path
import sys

from independent import selected_cases
from scan import distinct_factors, least_factors, primitive_root, subgroup, triangle_products


def main(census):
    source = json.loads(census.read_bytes())
    failed = source['counterexamples']
    primes = sorted({row['p'] for row in failed})
    independent = {(r['p'], r['q']): r for r in selected_cases(primes)}
    limit = max(primes)
    least = least_factors(limit)
    hypotenuses, products = triangle_products(limit)
    rows = []
    for row in failed:
        p, q = row['p'], row['q']
        check = independent[p, q]
        assert all(row[key] == check[key] for key in ('p', 'q', 'hits', 'total', 'exponent'))
        factors = distinct_factors(p-1, least)
        small = [r for r in factors if r <= 8*len(factors)*(len(factors)+1)]
        g = primitive_root(p, factors)
        total = bisect_left(hypotenuses, p)
        residues = products[:total] % p
        selected = residues[subgroup(p, q, g)[residues]]
        assert len(selected) == row['hits'] and total == row['total']
        for r in small:
            selected = selected[~subgroup(p, r, g)[selected]]
        conditional = len(selected)
        assert small == check['small_primes'] and conditional == check['small_survivor_hits']
        rows.append({**row, 'small_primes': small, 'conditional_hits': conditional,
                     'conditional_lhs': q*conditional, 'rhs': 2*total})
    return {'upper_inclusive': source['upper_inclusive'], 'verified_exceptions': rows,
            'conditional_violations': [r for r in rows if r['conditional_lhs'] > r['rhs']]}


if __name__ == '__main__':
    census = Path(sys.argv[1])
    print(json.dumps(main(census), indent=2))
