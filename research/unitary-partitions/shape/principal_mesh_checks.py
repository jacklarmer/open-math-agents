"""Replay the principal Toeplitz mesh comparisons using only the Python standard library."""

import json
from decimal import Decimal, localcontext
from math import ceil, log, prod
from pathlib import Path

from check_shape import bareiss, determinant, direct_product
from check_relative_saddle import exact_coefficients, saddle, unitary_sums


HERE = Path(__file__).resolve().parent
SIZES = (300, 1000, 2400)
PRECISIONS = (110, 170)
D = Decimal


def moments(weights, distinct, t, cutoff):
    ratio = (-t).exp()
    q = D(1)
    mean = variance = D(0)
    for m in range(1, cutoff + 1):
        q *= ratio
        den = 1 + q if distinct else 1 - q
        term = weights[m] * m * q / den
        mean += term
        variance += m * term / den
    return mean, variance


def saddle_variance(weights, distinct, n, initial, digits):
    t = D(str(initial))
    cutoff = ceil((digits + 24) * log(10) / initial)
    assert cutoff < len(weights)
    tolerance = D(10) ** (8 - digits)
    for _ in range(12):
        mean, variance = moments(weights, distinct, t, cutoff)
        delta = (mean - n) / variance
        if abs(delta) < tolerance:
            break
        t += delta
    else:
        raise ArithmeticError("saddle iteration failed")
    # w(m) ≤ m². This geometric tail majorizes both the omitted mean and variance.
    first = cutoff + 1
    r = (-t).exp()
    tail = 4 * D(first)**4 * r**first / (1 - r * (1 + D(1)/first)**4)
    assert tail > 0 and tail < tolerance and r**first < D("0.5")
    return t, variance, cutoff, tail


def meshes(sigma, n):
    near = round(D("0.8") * sigma)
    return {
        "fixed_unequal_six": [0, 1, 2, 4, 7, 11],
        "unequal_sigma_scale": [0, round(D("0.4") * sigma), round(D("1.3") * sigma),
                                round(D("2.75") * sigma)],
        "coalescent_pairs_at_sigma_scale": [0, 1, near, near + 3],
        "three_sublinear_and_sigma_scales": [0, 1, round(sigma.sqrt()), near, near + 2],
        "two_near_pairs_and_far_pair": [0, 1, near, near + 2, n + 3, n + 7],
        "all_gaps_exceed_n": [0, n + 1, 2*n + 4],
    }


def gaussian_determinant(nodes, variance):
    """Positive-definite Cholesky and cancellation-prone Leibniz as an independent check."""
    matrix = [[(-D((r-s)**2)/(2*variance)).exp() for s in nodes] for r in nodes]
    size = len(nodes)
    lower = [[D(0)] * size for _ in nodes]
    for i in range(size):
        for j in range(i + 1):
            residue = matrix[i][j] - sum((lower[i][k]*lower[j][k] for k in range(j)), D(0))
            if i == j:
                assert residue > 0
                lower[i][i] = residue.sqrt()
            else:
                lower[i][j] = residue / lower[j][j]
    value = prod((lower[i][i]**2 for i in range(size)), start=D(1))
    cross_error = abs(determinant(matrix)/value - 1)
    assert cross_error < D("1e-25")
    return value, cross_error


def exact_minor(coefficients, n, nodes):
    indices = [[n+r-s for s in nodes] for r in nodes]
    matrix = [[coefficients[k] if k >= 0 else 0 for k in row] for row in indices]
    d = bareiss(matrix)
    assert determinant(matrix) == d and d > 0
    return d, sum(k < 0 for row in indices for k in row), min(map(min, indices)), max(map(max, indices))


def fmt(x):
    return format(x, ".30g")


def main():
    max_index = 3*max(SIZES) + 4
    weights = unitary_sums(9000)
    report = {
        "definition": "exact det(a[n+r_i-r_j])/a[n]^d divided by "
                      "det(exp(-(r_i-r_j)^2/(2*variance_n))); a[k]=0 when k<0",
        "n": SIZES, "precision_digits": PRECISIONS, "max_coefficient_index": max_index,
        "validation": "Exact Euler recurrence agrees with direct product through 60. "
                      "Integer Bareiss and Leibniz agree for every matrix. Decimal Cholesky "
                      "and Leibniz are compared at each precision, each with its own "
                      "refined saddle and tail cutoff. Decimal entries retain 30 significant digits.",
        "sequences": {},
    }
    for name, distinct in (("A301981", False), ("A301982", True)):
        a = exact_coefficients(weights, max_index, distinct)
        assert a[:61] == direct_product(60, distinct)
        rows = []
        for n in SIZES:
            initial, _ = saddle(weights[:max(SIZES)+1], distinct, n)
            estimates, audit = {}, []
            for digits in PRECISIONS:
                with localcontext() as ctx:
                    ctx.prec = digits
                    t, variance, cutoff, tail = saddle_variance(weights, distinct, n, initial, digits)
                    audit.append({"precision": digits, "saddle": fmt(t), "variance": fmt(variance),
                                  "cutoff": cutoff, "tail_upper_bound": fmt(tail)})
                    for case, nodes in meshes(variance.sqrt(), n).items():
                        assert nodes == sorted(set(nodes))
                        det, cross_error = gaussian_determinant(nodes, variance)
                        estimates.setdefault(case, []).append((nodes, det, cross_error))
            cases = []
            with localcontext() as ctx:
                ctx.prec = PRECISIONS[-1]
                for case, ((low_nodes, low, low_cross), (nodes, high, high_cross)) in estimates.items():
                    assert nodes == low_nodes
                    precision_error = abs(low/high - 1)
                    assert precision_error < D("1e-35")
                    det, negatives, smallest, largest = exact_minor(a, n, nodes)
                    normalized = D(det) / D(a[n]**len(nodes))
                    ratio = normalized / high
                    if case == "all_gaps_exceed_n":
                        assert det == a[n]**len(nodes)
                    cases.append({"family": case, "nodes": nodes, "min_index": smallest,
                                  "max_index": largest, "negative_entries": negatives,
                                  "exact_determinant": str(det), "normalized_determinant": fmt(normalized),
                                  "gaussian_determinant": fmt(high), "ratio": fmt(ratio),
                                  "signed_relative_error": fmt(ratio - 1),
                                  "precision_relative_difference": fmt(precision_error),
                                  "leibniz_cholesky_relative_differences": [fmt(low_cross), fmt(high_cross)]})
                    print(name, n, case, f"{ratio:.10f}", f"{high:.3e}", negatives)
            rows.append({"n": n, "coefficient": str(a[n]), "saddle_checks": audit, "meshes": cases})
        report["sequences"][name] = rows
    (HERE / "principal-mesh-checks.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
