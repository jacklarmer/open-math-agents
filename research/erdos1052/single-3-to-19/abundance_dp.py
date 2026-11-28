r"""Exact uniform abundancy bounds when the sole repeated odd prime is 3^19.

Assume a >= 262 and write P for the simple odd primes of n. The unitary
balance supplies each prime in F = FORCED exactly once from 3^19+1 and the
factors p+1 for p in F (checked below). Thus no p outside F has a divisor
from F in p+1. The same unique-source rule implies that any prime q in
P\F divides p+1 for at most one p in P. Among all odd divisors q>3 of
p+1, choose one whenever available. The chosen edges partition P\F into
disjoint chains. The bottom of each chain is a prime q=2^i 3^j - 1.

Going upwards from q, the next prime is at least 2q-1. At depth k it is
at least 1+2^k(q-1), so multiplying the corresponding upper bounds on
1+1/p telescopes to at most (q+1)/(q-1) for the entire chain. The cutoff
B only separates exact finite transitions from this proved uniform tail.
There is no upper cutoff on the size of n or any of its prime factors.

The finite DP gives each prime a budget for the sum of v_3(p+1) in its
chain, then combines the chain bottoms within the single global budget.
Relaxations may count infeasible combinations, all in the upper direction.
All arithmetic affecting the certificate uses integers or exact fractions.
"""

from argparse import ArgumentParser
from array import array
from collections import Counter
from fractions import Fraction
from math import isqrt, prod


FORCED = frozenset((5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917))
SCALE = 10**15


def ceil_div(a, b):
    return (a + b - 1) // b


def valuation(n, p):
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def validate_core():
    """Check the forced graph, exact sources and the residual 3-budget."""
    assert 3**19 + 1 == 4 * 2851 * 101917
    for q in FORCED:
        assert all(q % d for d in range(2, isqrt(q) + 1))
    sources = Counter()
    for base in [3**19, *FORCED]:
        remainder = base + 1
        for q in [2, 3, *FORCED]:
            v = valuation(remainder, q)
            sources[q] += v
            remainder //= q**v
        assert remainder == 1
    assert all(sources[q] == 1 for q in FORCED)
    reachable = {2851, 101917}
    for _ in FORCED:
        reachable |= {q for q in FORCED if any((p + 1) % q == 0 for p in reachable)}
    assert reachable == FORCED
    assert sources[3] == 5
    return 19 - sources[3]


def smallest_factors(bound):
    factors = array("I", range(bound + 2))
    for p in range(2, isqrt(bound + 1) + 1):
        if factors[p] == p:
            for j in range(p * p, bound + 2, p):
                if factors[j] == j:
                    factors[j] = p
    return factors


def prime_table(bound):
    """All locally admissible primes in ascending order, before exclusions."""
    factors = smallest_factors(bound)
    result = {}
    for q in range(5, bound + 1, 2):
        if factors[q] != q or q in FORCED:
            continue
        n = q + 1
        n >>= valuation(n, 2)
        cost = valuation(n, 3)
        n //= 3**cost
        children = []
        while n > 1:
            d = factors[n]
            if d not in result or n % (d * d) == 0:
                break
            children.append(d)
            n //= d
        if n == 1:
            result[q] = (cost, tuple(children))
    return result


def residual_upper(bound, table, budget, excluded=(), seed_17=False):
    """Upper bound on the product over P outside the fixed 10-prime core."""
    allowed = {}
    parents = {}
    for q, (cost, children) in table.items():
        if q in excluded or not all(d in allowed for d in children):
            continue
        allowed[q] = (cost, children)
        for d in children:
            parents.setdefault(d, []).append(q)

    # If the next prime exceeds B, its whole continuation contributes at
    # most (B+1)/(B-1). If 17 is sourced by 2^a+1, it has no parent.
    uncomputed = ceil_div(SCALE * (bound + 1), bound - 1)
    gains = {}
    for q, (cost, _) in reversed(allowed.items()):
        values = [0] * (budget + 1)
        for b in range(cost, budget + 1):
            continuation = uncomputed
            if seed_17 and q == 17:
                continuation = SCALE
            else:
                for p in parents.get(q, ()):
                    continuation = max(continuation, gains[p][b - cost])
            values[b] = ceil_div((q + 1) * continuation, q)
        gains[q] = values

    best = [SCALE] * (budget + 1)
    for q, (_, children) in allowed.items():
        if children:
            continue
        previous = best.copy()
        for b in range(budget + 1):
            for c in range(b + 1):
                candidate = ceil_div(previous[b - c] * gains[q][c], SCALE)
                best[b] = max(best[b], candidate)

    # For 2^i 3^j - 1 > B, j>0 consumes at least one budget unit. A maximum
    # of 'budget' such leaves costs at most the same telescoping majorant
    # per leaf. For j=0, write h=floor(log2 B) and overcount all i>=h+1.
    # The inverse tail product is at least 1 - sum_{i>=h+1} 2^(1-i).
    h = bound.bit_length() - 1
    mersenne_tail = Fraction(2 ** (h - 1), 2 ** (h - 1) - 1)
    smooth_tail = Fraction(bound + 1, bound - 1) ** budget
    return Fraction(best[budget], SCALE) * mersenne_tail * smooth_tail


def decimal_ceiling(q, places=9):
    denominator = 10**places
    numerator = ceil_div(q.numerator * denominator, q.denominator)
    return f"{numerator // denominator}.{numerator % denominator:0{places}d}"


def check_surviving_prefixes(core):
    """Local balance inequalities bracket the target in both indicated branches.

    These prefixes respect every p+1 factor from the selected odd primes, with
    one source maximum for each simple q. At cutoff 500000 choose a large prime
    ell>500000: for a=ell the only seed prime <=500000 is 3, and for a=4*ell
    it is 17, by the order of 2. Future donors are left unresolved. Adding the
    Mersenne prime 524287 crosses the target in both cases. This is a diagnostic
    for the partial search, not a unitary-perfect completion.
    """
    cases = [
        (False, (17, 47, 67, 71, 127, 191, 281, 283, 383, 761, 4583, 36527, 102643)),
        (True, (17, 47, 53, 71, 127, 191, 281, 383, 1531, 3391, 4583, 27127,
                73327, 434803)),
    ]
    mersenne = 2**19 - 1
    for seed, prefix in cases:
        src = Counter({17: 1} if seed else {})
        cost = 5 + (0 if seed else 1)
        for p in (*prefix, mersenne):
            assert all(p % d for d in range(2, isqrt(p) + 1))
            n = (p + 1) >> valuation(p + 1, 2)
            exponent = valuation(n, 3)
            cost += exponent
            n //= 3**exponent
            for q in prefix:
                v = valuation(n, q)
                src[q] += v
                n //= q**v
            assert n == 1
        assert cost <= 19 and max(src.values()) == 1
        ratio = core * prod(Fraction(p + 1, p) for p in prefix)
        assert ratio * Fraction(2**262 + 1, 2**262) < 2
        assert ratio * Fraction(mersenne + 1, mersenne) > 2
        print(f"surviving prefix seed17={seed}, 3-budget left={19-cost}, "
              f"relative deficit<={decimal_ceiling(2/ratio-1, 12)}")


def main():
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--cutoff", type=int, default=500000)
    args = parser.parse_args()
    if args.cutoff < 4:
        parser.error("the cutoff must be at least 4")
    budget = validate_core()
    table = prime_table(args.cutoff)
    # Since a>=262, balance requires an outside product at least 'needed'.
    core = Fraction(3**19 + 1, 3**19) * prod(Fraction(q + 1, q) for q in FORCED)
    needed = Fraction(2, 1) / (core * Fraction(2**262 + 1, 2**262))
    assert Fraction(1140348, 1000000) < needed
    print(f"B={args.cutoff}  candidate primes={len(table)}  3-budget={budget}")
    print("Every solution needs residual abundancy > 1.140348")
    for excluded, seed in [
        ((17,), False),
        ((47, 53), False), ((47, 71), False), ((53, 71), False),
        ((47,), True), ((53,), True),
    ]:
        upper = residual_upper(args.cutoff, table, budget, excluded, seed)
        assert upper < needed, f"insufficient cutoff for {excluded}, seed17={seed}"
        print(f"excluded={excluded!s:10} seed17={str(seed):5} upper<={decimal_ceiling(upper)}")
    # Orders: 47 and 71 can never divide 2^a+1, while 53 requires v_2(a)=1.
    # The upstream sieve excludes v_2(a)=1. If a=4 mod 8, 17 divides 2^a+1.
    for q, order in [(47, 23), (53, 52), (71, 35), (17, 8)]:
        assert pow(2, order, q) == 1
        assert all(pow(2, d, q) != 1 for d in range(1, order))
    check_surviving_prefixes(core)


if __name__ == "__main__":
    main()
