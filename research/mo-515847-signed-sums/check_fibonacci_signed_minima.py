"""Check the exact minima and the complete list of minimizing signings."""

from itertools import product


def check(x, y, max_length):
    terms = [x, x + y]
    while len(terms) < max_length:
        terms.append(terms[-1] + terms[-2])
    for n in range(max_length + 1):
        q, r = divmod(n, 3)
        expected = (0, x, y)[r]
        optimal_count = 0
        for signs in product((-1, 1), repeat=n):
            value = abs(sum(s * a for s, a in zip(signs, terms)))
            assert value >= expected
            cancels = r != 2 or signs[0] != signs[1]
            for j in range(r, n, 3):
                cancels &= signs[j] == signs[j + 1] == -signs[j + 2]
            assert (value == expected) == cancels
            optimal_count += value == expected
        assert optimal_count == 2 ** (q + (r != 0))


examples = [(x, y, 8) for x in range(1, 10) for y in range(1, 10)]
examples += [(8, 5, 17), (101, 102, 15), (1, 1000, 13), (1000, 1, 13)]
for case in examples:
    check(*case)
print(f"Verified exact minima and every minimizing signing in {len(examples)} cases.")
print("For (x,y)=(8,5), the first six nonempty prefix minima are 8,5,0,8,5,0.")
