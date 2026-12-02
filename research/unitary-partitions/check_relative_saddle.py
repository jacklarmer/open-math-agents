"""Compare exact Euler-product coefficients with the saddle approximation."""

from math import exp, expm1, fsum, gcd, log, log1p, pi


SAMPLE = (100, 600, 2400)


def unitary_sums(limit):
    weights = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for q in range(1, limit // d + 1):
            if gcd(d, q) == 1:
                weights[d * q] += d
    return weights


def exact_coefficients(weights, nmax, distinct):
    # b[k] is the coefficient of z^k in z G'(z)/G(z).
    b = [0] * (nmax + 1)
    for m in range(1, nmax + 1):
        for j in range(1, nmax // m + 1):
            sign = -1 if distinct and j % 2 == 0 else 1
            b[m * j] += sign * m * weights[m]
    a = [1]
    for n in range(1, nmax + 1):
        numerator = sum(b[k] * a[n - k] for k in range(1, n + 1))
        value, remainder = divmod(numerator, n)
        assert remainder == 0
        a.append(value)
    return a


def saddle(weights, distinct, n):
    sign = 1 if distinct else -1
    parts = range(1, len(weights))

    def mean(t):
        return fsum(weights[m] * m * q / (1 + sign * q)
                    for m in parts if (q := exp(-m * t)))

    lo, hi = 0.0, 1.0
    while mean(hi) > n:
        hi *= 2
    for _ in range(60):
        mid = (lo + hi) / 2
        if mean(mid) > n:
            lo = mid
        else:
            hi = mid
    t = (lo + hi) / 2
    q = [exp(-m * t) for m in range(len(weights))]
    log_product = fsum(sign * weights[m] * log1p(sign * q[m]) for m in parts)
    variance = fsum(weights[m] * m * m * q[m] / (1 + sign * q[m])**2
                    for m in parts)
    log_estimate = log_product + n * t - 0.5 * log(2 * pi * variance)
    return t, log_estimate


def main():
    nmax = max(SAMPLE)
    # Repeat the numerical computation at twice the cutoff to check truncation.
    weights = unitary_sums(2 * nmax)
    print("sequence n t exact/saddle-1 (exact/saddle-1)/t^2 limit")
    for sequence, distinct in (("A301981", False), ("A301982", True)):
        a = exact_coefficients(weights, nmax, distinct)
        assert a[:4] == ([1, 1, 3, 7] if distinct else [1, 1, 4, 8])
        A = (3 / 4 if distinct else 1) * pi**2 / 6
        for n in SAMPLE:
            t, log_estimate = saddle(weights, distinct, n)
            t_short, log_short = saddle(weights[:nmax + 1], distinct, n)
            assert abs(t - t_short) < 1e-13 and abs(log_estimate - log_short) < 1e-11
            error = expm1(log(a[n]) - log_estimate)
            print(f"{sequence} {n:4d} {t:.9f} {error:.9f} "
                  f"{error / t**2:.7f} {-5 / (36 * A):.7f}")


if __name__ == "__main__":
    main()
