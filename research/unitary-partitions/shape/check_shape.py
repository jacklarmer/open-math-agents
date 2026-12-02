"""Check fixed Toeplitz minors of the two unitary-divisor Euler products."""

import json
import sys
from fractions import Fraction
from itertools import permutations
from math import comb, exp, factorial, fsum, gcd, prod, sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_relative_saddle import SAMPLE, exact_coefficients, saddle, unitary_sums


def direct_product(limit, distinct):
    """Truncate and multiply actual binomial factors; compute weights by trial divisors."""
    coeffs = [1] + [0] * limit
    for m in range(1, limit + 1):
        weight = sum(d for d in range(1, m + 1) if m % d == 0 and gcd(d, m // d) == 1)
        factors = [comb(weight, j) if distinct else comb(weight + j - 1, j)
                   for j in range(limit // m + 1)]
        coeffs = [sum(factors[j] * coeffs[k - j * m] for j in range(k // m + 1))
                  for k in range(limit + 1)]
    return coeffs


def determinant(matrix):
    """Leibniz formula with Python integers, at most 4! terms."""
    n = len(matrix)
    total = 0
    for perm in permutations(range(n)):
        inversions = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        term = prod(matrix[i][perm[i]] for i in range(n))
        total += -term if inversions % 2 else term
    return total


def bareiss(matrix):
    """Independent fraction-free elimination for the integer determinant."""
    a = [row.copy() for row in matrix]
    n = len(a)
    sign, previous = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k] != 0), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(numerator, previous)
                assert remainder == 0
        previous = a[k][k]
    return sign * a[-1][-1]


def variance_at(weights, distinct, t):
    sign = 1 if distinct else -1
    return fsum(w * m * m * q / (1 + sign * q)**2
                for m, w in enumerate(weights[1:], 1) if (q := exp(-m * t)))


def vandermonde(indices):
    return prod(b - a for i, b in enumerate(indices) for a in indices[:i])


def minor_record(coeffs, n, rows, columns, t, variance):
    d = len(rows)
    matrix = [[coeffs[n + r - s] for s in columns] for r in rows]
    det = determinant(matrix)
    assert bareiss(matrix) == det
    leading = Fraction(vandermonde(rows) * vandermonde(columns),
                       prod(factorial(j) for j in range(d)))
    shift = sum(rows) - sum(columns)
    exact_part = Fraction(det, coeffs[n] ** d) / leading
    ratio = float(exact_part) * variance ** (d * (d - 1) // 2) * exp(-t * shift)
    return {
        "rows": rows,
        "columns": columns,
        "sum_rows_minus_sum_columns": shift,
        "vandermonde_factor": str(leading),
        "exact_determinant": str(det),
        "normalized_ratio": ratio,
    }


def main():
    nmax = max(SAMPLE) + 4
    weights = unitary_sums(2 * nmax)
    report = {
        "index_convention": "entry(i,j) = a[n+rows[i]-columns[j]]",
        "ratio": "D * variance^(d(d-1)/2) * exp(-t*(sum(rows)-sum(columns)))"
                 " / (a[n]^d * Vandermonde(rows)*Vandermonde(columns)/prod(j!,0<=j<d))",
        "saddle_truncation": 2 * nmax,
        "short_saddle_truncation": nmax,
        "independent_product_checked_through_n": 108,
        "determinant_check": "integer Leibniz expansion and fraction-free Bareiss elimination agree",
        "sequences": {},
    }
    for name, distinct in (("A301981", False), ("A301982", True)):
        coeffs = exact_coefficients(weights, nmax, distinct)
        assert direct_product(108, distinct) == coeffs[:109]
        samples = []
        for n in SAMPLE:
            t, _ = saddle(weights, distinct, n)
            variance = variance_at(weights, distinct, t)
            short = weights[:nmax + 1]
            t_short, _ = saddle(short, distinct, n)
            variance_short = variance_at(short, distinct, t_short)
            assert abs(t_short - t) < 1e-13
            assert abs(variance_short - variance) < 1e-12 * variance
            choices = [(list(range(d)), list(range(d))) for d in (2, 3, 4)]
            choices.append(([0, 2, 4], [1, 2, 5]))
            minors = [minor_record(coeffs, n, r, s, t, variance) for r, s in choices]
            assert int(minors[0]["exact_determinant"]) == coeffs[n]**2 - coeffs[n-1]*coeffs[n+1]
            samples.append({"n": n, "coefficient": str(coeffs[n]), "t": t,
                            "variance": variance, "sigma": sqrt(variance), "minors": minors})
            print(name, n, *(f"{item['normalized_ratio']:.10g}" for item in minors))
        report["sequences"][name] = samples
    (HERE / "shape_checks.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
