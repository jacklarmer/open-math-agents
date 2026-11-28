"""Check inclusion maximality of the matched-fibre construction when u = 1.

Run after verify_cube.py. Takes the square witness, then the cube witness.
"""
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys


def verify_maximal(square_file, cube_file):
    m = 275
    n = m*m
    q = 211
    half = pow(2, -1, n)
    square_data = json.loads(Path(square_file).read_text(encoding="utf-8-sig"))
    cube_data = json.loads(Path(cube_file).read_text(encoding="utf-8-sig"))
    if cube_data.get("multiplier", 1) != 1:
        raise ValueError("This maximality check requires multiplier one")
    digits = set(square_data["digits"])
    square = {a + m*((b+t) % m)
              for a, t in zip(square_data["digits"], square_data["shifts"], strict=True)
              for b in digits} | set(square_data["extras"])
    residues = set(range(n))
    sum_holes = residues.difference((a+b) % n for a,b in combinations_with_replacement(square,2))
    endpoint_holes = residues.difference((2*a-b) % n for a in square for b in square)

    # A point in any old row must avoid both the endpoint and midpoint
    # completions of its own row. That test alone saturates each old row.
    if any((2*h) % n in sum_holes for h in endpoint_holes):
        raise ValueError("The square is not saturated by its own progressions")

    shifts = {}
    for a in digits:
        b = (2*q-a) % m
        if b not in digits or a == b:
            raise ValueError("The old rows do not form the required matching")
        shifts[a] = (2*q-a-b)//m if a > b else 0

    # A point x + m*h in any other row must satisfy every constraint
    # imposed by the old rows. For x as an endpoint this means h-c lies
    # outside 2S-S. For x as a midpoint, 2h-c lies outside S+S.
    for x in set(range(m)) - digits - {q}:
        midpoint_carries = {(a+b-2*x)//m + shifts[a]+shifts[b]
                            for a,b in combinations_with_replacement(digits,2)
                            if (a+b-2*x) % m == 0}
        endpoint_carries = {(2*a-b-x)//m + 2*shifts[a]-shifts[b]
                            for a in digits for b in digits if (2*a-b-x) % m == 0}
        if not endpoint_carries:
            raise ValueError(f"Unexpected low endpoint hole at {x}")
        first = endpoint_carries.pop()
        allowed = {(h+first) % n for h in endpoint_holes}
        for c in endpoint_carries:
            allowed.intersection_update((h+c) % n for h in endpoint_holes)
        for c in midpoint_carries:
            allowed.intersection_update(((z+c)*half) % n for z in sum_holes)
        if allowed:
            raise ValueError(f"The complete old rows leave a candidate above {x}")

    # In the row over q, twice each additional high digit must lie in the
    # complement of S+S. The selected set U saturates that complement.
    chosen = set(cube_data["U"])
    completions = {(2*a-b) % n for a in chosen for b in chosen}
    completions.update(((a+b)*half) % n for a,b in combinations_with_replacement(chosen,2))
    if sum_holes - completions:
        raise ValueError("The row above 211 admits a further point")
    print("All outside residues would create a progression. The cube is inclusion-maximal.")


if __name__ == "__main__":
    verify_maximal(*sys.argv[1:])
