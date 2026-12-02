"""Replay the finite twin-prime index exclusion with Python's standard library.

Usage: python verify_indices.py [indices-10000-mod.json]
"""
import argparse
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path

EXPECTED = "74525af31bbb47718ad934f22f2999baad8b14944df307557d3ce9077249941e"


def prime_index(n):
    if n < 2:
        return False
    return all(n % d for d in range(2, isqrt(n) + 1))


def verify(record):
    if record["limit"] != 10000:
        raise ValueError("Expected the full interval through 10000.")
    candidates = {r for r in range(97, 10001) if r % 4 == 1 and prime_index(r)}
    found = set()
    methods = (("small", 534), ("modular", 65))
    for method, total in methods:
        rows = record[method]
        if len(rows) != total:
            raise ValueError(f"Incorrect number of rows for {method}.")
        for index, offset, witness in rows:
            if index not in candidates or offset not in (1, 3) or index in found:
                raise ValueError(f"Invalid or repeated candidate {index} in {method}.")
            found.add(index)
            modulus = (1 << index) - offset
            if method == "small":
                if not (1 < witness < modulus and modulus % witness == 0):
                    raise ValueError(f"The divisor witness fails at {index}.")
            else:
                if witness != 3 or gcd(witness, modulus) != 1:
                    raise ValueError(f"The Fermat witness is incompatible at {index}.")
                if pow(witness, modulus - 1, modulus) == 1:
                    raise ValueError(f"The Fermat counterexample fails at {index}.")
    if found != candidates or record["primeIndexCount"] != len(candidates):
        raise ValueError("The certified rows do not cover every eligible index.")
    if record["unresolved"] or record["unfactored"] != [r for r, _, _ in record["modular"]]:
        raise ValueError("The search summary differs from its certified rows.")
    if next(r for r in range(10001, 10010) if r % 4 == 1 and prime_index(r)) != 10009:
        raise ValueError("The endpoint of the integer exclusion failed to verify.")
    return {"lower": 97, "upper": 10000, "eligiblePrimeIndices": len(candidates),
            "properDivisors": 534, "coprimeFermatCounterexamples": 65,
            "firstCompatibleIndexAboveInterval": 10009}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path,
                        default=Path(__file__).with_name("indices-10000-mod.json"))
    path = parser.parse_args().input
    raw = path.read_bytes()
    digest = sha256(raw).hexdigest()
    if digest != EXPECTED:
        raise SystemExit("The input SHA-256 differs from the frozen finite certificate.")
    print(json.dumps(dict(sha256=digest, **verify(json.loads(raw))), sort_keys=True))


if __name__ == "__main__":
    main()
