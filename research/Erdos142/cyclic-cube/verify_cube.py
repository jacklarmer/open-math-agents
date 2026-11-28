"""Directly check the cyclic three-term progression witness from its two JSON files.

python verify_cube.py [holes-or-flat-list.json] [square.json]

The optional integer "multiplier" scales the larger residue's high-digit set
in each matched pair. Every listed member of U supplies one actual addition.
"""
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import sys


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def verify_free(points, modulus):
    # For each pair, test either choice of midpoint.
    for a, b in combinations(points, 2):
        if (2*a-b) % modulus in points or (2*b-a) % modulus in points:
            raise ValueError(f"Progression through {a} and {b} modulo {modulus}")


def verify(holes_path, square_path):
    m = 275
    M = m*m
    modulus = m*M
    square_data = read_json(square_path)
    digits = square_data["digits"]
    square = {a + m*((b+t) % m) for a,t in zip(digits,square_data["shifts"],strict=True)
              for b in digits} | set(square_data["extras"])
    if (len(digits) != 40 or len(set(digits)) != 40
            or len(square) != len(digits)**2 + len(square_data["extras"])
            or any(not 0 <= x < m for x in digits) or any(not 0 <= x < M for x in square)):
        raise ValueError("Digit or square input has the wrong size or range")
    verify_free(set(digits), m)
    verify_free(square, M)

    data = read_json(holes_path)
    U = data["U"] if isinstance(data,dict) else data
    multiplier = data.get("multiplier",1) if isinstance(data,dict) else 1
    if gcd(multiplier,M) != 1:
        raise ValueError("High-digit multiplier must be a unit")
    if len(set(U)) != len(U) or any(not 0 <= z < M for z in U):
        raise ValueError("Extra coordinates must be distinct canonical residues")
    verify_free(set(U), M)
    partner = {(multiplier*s) % M for s in square}
    if any((z-s) % M in partner for z in U for s in square):
        raise ValueError("An extra coordinate belongs to S + uS")

    # Reconstruct the witness. These pairing and shift formulas choose the
    # base rows; progression-freeness of the additions is tested directly.
    special = 211
    if any((2*a-b) % m == special for a in digits for b in digits):
        raise ValueError("The extra low digit can be a progression endpoint")
    rows = {}
    for a,b in combinations(sorted(digits),2):
        if (2*special-a-b) % m == 0:
            if a in rows or b in rows:
                raise ValueError("The matching repeats a low digit")
            rows[a] = (1,0)
            rows[b] = (multiplier,(2*special-a-b)//m)
    if set(rows) != set(digits):
        raise ValueError("Incomplete set of base rows")
    base = {a + m*((t*y+offset) % M)
            for a,(t,offset) in rows.items() for y in square}
    # A progression wholly in the base projects to a constant low digit:
    # D is free and 2 is invertible. In that row the affine image of the
    # free square excludes any nonconstant progression.
    extra = {special + m*((z*pow(2,-1,M)) % M) for z in U}
    final = base | extra
    if len(base) != len(digits)*len(square) or len(final) != len(base)+len(U):
        raise ValueError("The reconstructed residues overlap")

    # Every remaining progression has an addition x either as its midpoint
    # or as one endpoint. Let y be the other endpoint or the midpoint,
    # respectively, and test the implied third point in the full witness.
    member = bytearray(modulus)
    for z in final:
        member[z] = 1
    for x in extra:
        for y in final:
            if x != y and (member[(2*x-y)%modulus] or member[(2*y-x)%modulus]):
                raise ValueError(f"Nonconstant cyclic progression through {x} and {y}")
    print(f"Verified {len(base)} base points + {len(extra)} additions = {len(final)} "
          f"distinct points modulo {modulus}, multiplier {multiplier}.")
    return final


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    holes = Path(sys.argv[1]) if len(sys.argv)>1 else root/"cube.json"
    square = Path(sys.argv[2]) if len(sys.argv)>2 else root/"square.json"
    verify(holes,square)
