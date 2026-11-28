"""Verify the mod-5 necessary condition for 69 five-AP-free sites in [1,117]."""

from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

import numba
import numpy as np
from numba import njit


LENGTHS = (24, 24, 23, 23, 23)
CAPACITIES = (17, 17, 16, 16, 16)
TARGET = 69
# Anderson's witness5, shifted right by one: bit j represents the point j+1.
LOWER_MASK = 0xF3BD2E79DE97308F53DA7201E3DEF


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def progressions(n):
    return [tuple(a + j * d for j in range(5))
            for d in range(1, (n - 1) // 4 + 1) for a in range(n - 4 * d)]


ALL_APS = progressions(117)
AP_MASKS = [sum(1 << x for x in ap) for ap in ALL_APS]
# Each crossing AP has one site per residue. Store its five within-fiber indices.
CROSSING = []
for ap in ALL_APS:
    if (ap[1] - ap[0]) % 5:
        row = [0] * 5
        for x in ap:
            row[x % 5] = x // 5
        CROSSING.append(row)


def validate_mask(mask, expected_size):
    require(0 <= mask < 1 << 117, "witness outside the interval")
    require(mask.bit_count() == expected_size, "unexpected witness size")
    require(all(mask & ap != ap for ap in AP_MASKS), "witness contains a five-AP")


@lru_cache(None)
def fiber_masks(length, size, endpoints):
    """Generate every internally AP-free fiber of the requested cardinality."""
    predecessors = [[sum(1 << (i - j * d) for j in range(1, 5))
                     for d in range(1, i // 4 + 1)] for i in range(length)]
    found = []
    ends = 1 | (1 << (length - 1))

    def visit(i, missing, mask):
        if missing == 0:
            if not endpoints or mask & ends == ends:
                found.append(mask)
            return
        if length - i < missing:
            return
        if all(mask & pred != pred for pred in predecessors[i]):
            visit(i + 1, missing - 1, mask | (1 << i))
        visit(i + 1, missing, mask)

    visit(0, size, 0)
    return np.asarray(found, dtype=np.int64)


def possible_forbidden(domain, length):
    """possible[F] iff a single mask in domain avoids every set bit of F."""
    possible = np.zeros(1 << length, dtype=np.bool_)
    possible[((1 << length) - 1) ^ domain] = True
    for j in range(length):
        halves = possible.reshape(-1, 2, 1 << j)
        halves[:, 0, :] |= halves[:, 1, :]
    return possible


@njit
def choose_sites(possible, blocked, sites, count, start, need, union, chosen):
    if need == 0:
        # All positive internal steps on a class of at most 24 sites.
        for d in range(1, 6):
            if chosen & (chosen >> d) & (chosen >> (2*d)) & (chosen >> (3*d)) & (chosen >> (4*d)):
                return -1, -1
        return union, chosen
    for j in range(start, count - need + 1):
        combined = union | blocked[j]
        if possible[combined]:
            result, mask = choose_sites(possible, blocked, sites, count, j + 1, need - 1,
                                        combined, chosen | (1 << sites[j]))
            if result >= 0:
                return result, mask
    return -1, -1


@njit
def forbidden_table(edges, a, b, sparse_length):
    # For fixed A,B and sparse site s, tabulate the D sites blocked by C.
    # Split C's bitmask into three bytes so each OR lookup is constant-time.
    table = np.zeros((sparse_length, 3, 256), dtype=np.int32)
    for pa, pb, pc, pd, s in edges:
        if ((a >> pa) & 1) and ((b >> pb) & 1):
            table[s, pc // 8, 1 << (pc % 8)] |= 1 << pd
    for s in range(sparse_length):
        for byte in range(3):
            for value in range(1, 256):
                bit = value & -value
                table[s, byte, value] = table[s, byte, bit] | table[s, byte, value - bit]
    return table


@njit(inline="always")
def forbidden_at(table, s, c0, c1, c2):
    return table[s, 0, c0] | table[s, 1, c1] | table[s, 2, c2]


@njit
def search(edges, a_masks, b_masks, c_masks, possible, sparse_length, sparse_size):
    blocked = np.empty(24, dtype=np.int32)
    sites = np.empty(24, dtype=np.int32)
    for ai, a in enumerate(a_masks):
        for bi, b in enumerate(b_masks):
            table = forbidden_table(edges, a, b, sparse_length)
            for ci, c in enumerate(c_masks):
                c0, c1, c2 = c & 255, (c >> 8) & 255, (c >> 16) & 255
                initial, chosen, need = 0, 0, sparse_size
                if sparse_length == 24:
                    initial = forbidden_at(table, 0, c0, c1, c2) | forbidden_at(table, 23, c0, c1, c2)
                    if not possible[initial]:
                        continue
                    chosen, need = (1 << 23) | 1, sparse_size - 2
                count = 0
                for s in range(sparse_length):
                    if (chosen >> s) & 1:
                        continue
                    forbidden = forbidden_at(table, s, c0, c1, c2)
                    if possible[initial | forbidden]:
                        sites[count], blocked[count] = s, forbidden
                        count += 1
                if count >= need:
                    union, occupied = choose_sites(possible, blocked, sites, count, 0, need, initial, chosen)
                    if union >= 0:
                        return ai, bi, ci, union, occupied
    return -1, -1, -1, -1, -1


def find_witness(sparse, size, losses):
    dense = [r for r in range(5) if r != sparse]
    domains = {r: fiber_masks(LENGTHS[r], CAPACITIES[r] - losses[r], r < 2) for r in dense}
    order = sorted(dense, key=lambda r: len(domains[r])) + [sparse]
    a, b, c, d = (domains[r] for r in order[:4])
    possible = possible_forbidden(d, LENGTHS[order[3]])
    edges = np.asarray([[row[r] for r in order] for row in CROSSING], dtype=np.int64)
    ai, bi, ci, forbidden, chosen = search(edges, a, b, c, possible, LENGTHS[sparse], size)
    if ai < 0:
        return None
    fourth = next(int(m) for m in d if int(m) & forbidden == 0)
    fibers = dict(zip(order, map(int, (a[ai], b[bi], c[ci], fourth, chosen))))
    mask = sum(1 << x for x in range(117) if fibers[x % 5] >> (x // 5) & 1)
    validate_mask(mask, size + sum(CAPACITIES[r] - losses[r] for r in dense))
    require(all(mask >> x & 1 for x in (0, 1, 115, 116)), "mandatory endpoint missing")
    return mask


def representative_cases(size):
    for sparse in range(5):
        dense = [r for r in range(5) if r != sparse]
        budget = sum(CAPACITIES[r] for r in dense) - (TARGET - size)
        if budget < 0:
            continue
        for values in product(range(budget + 1), repeat=4):
            if sum(values) != budget:
                continue
            losses = tuple(dict(zip(dense, values)).get(r, 0) for r in range(5))
            reflected = tuple(losses[(1 - r) % 5] for r in range(5))
            if (sparse, losses) <= ((1 - sparse) % 5, reflected):
                yield sparse, losses


def main():
    numba.set_num_threads(1)
    print(f"Python {sys.version.split()[0]}, NumPy {np.__version__}, Numba {numba.__version__}")
    print("Verifier SHA-256", sha256(Path(__file__).read_bytes()).hexdigest())
    print("External input: r_5(115) <= 67. Coordinates are zero-based.")
    require((len(ALL_APS), len(CROSSING)) == (1653, 1368), "progression counts")
    validate_mask(LOWER_MASK, 68)
    print(f"Lower witness: {LOWER_MASK:#x}, 68 sites, all 1653 progressions checked.")
    for n, cap, expected in [(23, 16, 619), (24, 17, 40)]:
        require(len(fiber_masks(n, cap + 1, False)) == 0, "fiber capacity too small")
        count = len(fiber_masks(n, cap, False))
        require(count == expected, "fiber maximizer count")
        print(f"Fiber length {n}: maximum {cap}, {count} maximizers.")

    possible = np.ones(1, dtype=np.bool_)
    empty = np.zeros(5, dtype=np.int32)
    for ap in progressions(23):
        result, _ = choose_sites(possible, empty, np.array(ap), 5, 0, 5, 0, 0)
        require(result < 0, "internal AP accepted")
    result, _ = choose_sites(possible, empty, np.array([0, 2, 3, 4, 5]), 5, 0, 5, 0, 0)
    require(result == 0, "AP-free five-site control rejected")
    print("Selector controls: all 55 short-fiber APs rejected; AP-free five-site mask accepted.")
    for sparse, total in [(0, 67), (2, 68)]:
        witness = find_witness(sparse, 2, (0,) * 5)
        require(witness is not None, "attainable dense-fiber control missed")
        print(f"Positive control: sparse={sparse} size=2 total={total} verified={witness:#x}")

    completed = 0
    for size, expected in enumerate((0, 0, 0, 2, 7, 20)):
        cases = list(representative_cases(size))
        require(len(cases) == expected, "unexpected number of reflection orbits")
        print(f"Sparse size {size}: {len(cases)} feasible capacity patterns up to reflection.", flush=True)
        for sparse, losses in cases:
            label = f"case {completed+1:02d}/29 size={size} sparse={sparse} losses={''.join(map(str, losses))}"
            print(f"BEGIN {label}", flush=True)
            witness = find_witness(sparse, size, losses)
            if witness is not None:
                raise RuntimeError(f"COUNTEREXAMPLE {label}, verified witness {witness:#x}")
            print(f"PASS  {label} no qualifying set", flush=True)
            completed += 1
    require(completed == 29, "incomplete enumeration")
    print("PASS all 29 cases. Every 69-point five-AP-free set at N=117 contains at least 6 sites per residue mod 5.")


if __name__ == "__main__":
    main()
