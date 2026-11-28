"""Compute the rational trace comparison directly for small integer exponents."""

from fractions import Fraction


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def power(a, exponent):
    result = [[int(i == j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(exponent):
        result = matmul(result, a)
    return result


def diagonal(entries):
    return [[x if i == j else 0 for j in range(len(entries))]
            for i, x in enumerate(entries)]


def trace_gap(b, r, s, t):
    br, rb = matmul(b, r), matmul(r, b)
    c, e = matmul(br, rb), matmul(rb, br)
    weight = power(b, s)
    lhs, rhs = matmul(weight, power(c, t)), matmul(weight, power(e, t))
    return sum(lhs[i][i] - rhs[i][i] for i in range(len(b)))


def main():
    b = diagonal([1, Fraction(1, 3), 0])
    path = [[0, 1, 0], [1, 0, 10], [0, 10, 0]]
    outside = trace_gap(b, path, 6, 2)
    assert outside == Fraction(-4460, 59049)
    print(f"Outside the region, (6,2) gives the exact gap {outside}.")
    positive_b = diagonal([1, 2, 3, 5])
    r = [[3, -2, 0, 1], [-2, 0, 2, -1], [0, 2, -2, 4], [1, -1, 4, -1]]
    for s, t in [(3, 2), (3, 3), (0, 3), (4, 0)]:
        gap = trace_gap(positive_b, r, s, t)
        assert gap >= 0
        if not s or not t:
            assert gap == 0
        print(f"Inside the region, ({s},{t}) gives the exact gap {gap}.")


if __name__ == "__main__":
    main()
