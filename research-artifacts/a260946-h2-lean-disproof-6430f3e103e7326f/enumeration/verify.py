"""Cross-check the two enumerations for the specific R1.H2 counterexample."""

import hashlib
import json
from math import isqrt, prod

import enumerate_euclid
import enumerate_legs


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def distinct_prime_factors(n):
    factors = []
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            factors.append(divisor)
            while n % divisor == 0:
                n //= divisor
        divisor += 1
    if n > 1:
        factors.append(n)
    return factors


def digest(triples):
    lines = (f"{a},{b},{c}\n" for a, b, c in triples)
    return hashlib.sha256("".join(lines).encode("ascii")).hexdigest()


def main():
    p, q, s = 12437, 3109, 2
    assert prime(p) and prime(q) and not prime(p // 2)
    factors = distinct_prime_factors(p - 1)
    assert 500 < p and p - 1 == 4 * q and 8 * s * (s + 1) < q
    assert factors == [2, q] and len(factors) == s

    euclid = sorted(enumerate_euclid.enumerate_triples(p))
    legs = sorted(enumerate_legs.enumerate_triples(p))
    assert euclid == legs and len(euclid) == len(set(euclid))
    hits = [t for t in euclid if enumerate_euclid.selected(t, p, q)]
    assert hits == [t for t in legs if enumerate_legs.selected(t, p)]
    assert q * len(hits) > 2 * len(euclid)

    # The factors of p-1 are exactly 2 and q. The order of this product is p-1.
    witness = next(t for t in legs if all(
        pow(prod(t), (p - 1) // divisor, p) != 1 for divisor in (2, q)
    ))
    report = {
        "step": "oeis-a260946.R1.H2",
        "p": p,
        "q": q,
        "s": s,
        "p_minus_one_prime_factors": factors,
        "all_triples": len(euclid),
        "all_triples_sha256": digest(euclid),
        "selected_triples": len(hits),
        "selected_triples_and_residues": [(*t, prod(t) % p) for t in hits],
        "left_side": q * len(hits),
        "right_side": 2 * len(euclid),
        "parent_primitive_root_witness": {
            "triple": witness,
            "product_mod_p": prod(witness) % p,
            "power_(p-1)/2": pow(prod(witness), (p - 1) // 2, p),
            "power_(p-1)/q": pow(prod(witness), (p - 1) // q, p),
        },
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
