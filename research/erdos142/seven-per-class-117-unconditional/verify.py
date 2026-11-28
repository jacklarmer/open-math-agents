"""Endpoint-free search for a 69-point five-AP-free subset of [0,116] with a small residue class."""
import argparse
from functools import lru_cache
from itertools import product
from math import comb, prod
from time import monotonic

import numba
import numpy as np
from numba import njit


LENGTHS = (24, 24, 23, 23, 23)
CAPACITIES = (17, 17, 16, 16, 16)
EXPECTED_COUNTS = {24: (40, 4011, 45242, 221226), 23: (619, 10157, 66206, 230225)}
EXPECTED_TRIPLES = 51_326_139_063


def require(condition, message):
    if not condition:
        raise ValueError(message)


def progressions(length):
    return [tuple(a + j * d for j in range(5))
            for d in range(1, (length - 1) // 4 + 1) for a in range(length - 4 * d)]


ALL_APS = progressions(117)
AP_MASKS = [sum(1 << x for x in ap) for ap in ALL_APS]
CROSSING = []
for ap in ALL_APS:
    if (ap[1] - ap[0]) % 5:
        row = [0] * 5
        for x in ap:
            row[x % 5] = x // 5
        CROSSING.append(row)


@njit
def has_internal_ap(mask, length):
    for d in range(1, (length - 1) // 4 + 1):
        if mask & (mask >> d) & (mask >> (2*d)) & (mask >> (3*d)) & (mask >> (4*d)):
            return True
    return False


@njit
def fixed_size_masks(length, size, capacity):
    """Visit every mask of the given popcount in increasing numeric order (Gosper successor)."""
    result = np.empty(capacity, np.int32)
    if size == 0:
        result[0] = 0
        return result
    count = 0
    mask = (1 << size) - 1
    while mask < 1 << length:
        if not has_internal_ap(mask, length):
            result[count] = mask
            count += 1
        low = mask & -mask
        raised = mask + low
        mask = raised | (((mask ^ raised) // low) >> 2)
    return result[:count].copy()


@lru_cache(None)
def free_masks(length, size):
    require(0 <= size <= length <= 24, "invalid finite fiber")
    return fixed_size_masks(length, size, comb(length, size))


@lru_cache(None)
def packed_domain(length, size):
    domain = free_masks(length, size)
    possible = np.zeros(1 << length, dtype=np.bool_)
    possible[((1 << length) - 1) ^ domain] = True
    for j in range(length):
        blocks = possible.reshape(-1, 2, 1 << j)
        blocks[:, 0, :] |= blocks[:, 1, :]
    return pack(possible)


def pack(values):
    """Bit b of word w represents feasibility of forbidden mask 32*w+b."""
    values = np.asarray(values, dtype=np.bool_)
    if len(values) % 32:
        values = np.pad(values, (0, -len(values) % 32))
    return np.packbits(values, bitorder="little").view("<u4")


@njit(inline="always")
def allowed(bits, mask):
    return (bits[mask >> 5] >> (mask & 31)) & 1


@njit
def forbidden_table(edges, a, b, length):
    # Store the sparse coordinate contiguously for the subsequent scan.
    raw = np.zeros((length, 3, 256), dtype=np.int32)
    for pa, pb, pc, pd, s in edges:
        if ((a >> pa) & 1) and ((b >> pb) & 1):
            raw[s, pc // 8, 1 << (pc % 8)] |= 1 << pd
    for s in range(length):
        for chunk in range(3):
            for byte in range(1, 256):
                low = byte & -byte
                raw[s, chunk, byte] = raw[s, chunk, low] | raw[s, chunk, byte - low]
    return np.ascontiguousarray(raw.transpose((1, 2, 0)))


@njit
def choose(bits, forbidden, sites, count, start, need, union, selected, length):
    if need == 0:
        if has_internal_ap(selected, length):
            return -1, -1
        return union, selected
    for j in range(start, count-need+1):
        new = union | forbidden[j]
        if allowed(bits, new):
            f, mask = choose(bits, forbidden, sites, count, j+1, need-1,
                             new, selected | (1 << sites[j]), length)
            if f >= 0:
                return f, mask
    return -1, -1


@njit
def scan(edges, A, B, C, bits, length, target):
    scratch = np.empty(24, np.int32)
    sites = np.empty(24, np.int32)
    forbidden = np.empty(24, np.int32)
    qualifiers = 0
    for ai, a in enumerate(A):
        for bi, b in enumerate(B):
            table = forbidden_table(edges, a, b, length)
            for ci, c in enumerate(C):
                c0, c1, c2 = c & 255, (c >> 8) & 255, (c >> 16) & 255
                active = 0
                for s in range(length):
                    f = table[0, c0, s] | table[1, c1, s] | table[2, c2, s]
                    scratch[s] = f
                    active += allowed(bits, f)
                if active < target:
                    continue
                qualifiers += 1
                count = 0
                for s in range(length):
                    if allowed(bits, scratch[s]):
                        sites[count], forbidden[count] = s, scratch[s]
                        count += 1
                f, selected = choose(bits, forbidden, sites, count, 0, target, 0, 0, length)
                if f >= 0:
                    return ai, bi, ci, f, selected, qualifiers
    return -1, -1, -1, -1, -1, qualifiers


def preflight():
    require((len(ALL_APS), len(CROSSING)) == (1653, 1368), "progression count")
    for length, cap in ((24, 17), (23, 16)):
        require(len(free_masks(length, cap+1)) == 0, "invalid fiber capacity")
        for loss, expected in enumerate(EXPECTED_COUNTS[length]):
            require(len(free_masks(length, cap-loss)) == expected, "fiber domain count")


def make_cases():
    cases = []
    for t in range(7):
        for s in range(5):
            dense = [r for r in range(5) if r != s]
            loss = sum(CAPACITIES[r] for r in dense) - (69-t)
            if loss < 0:
                continue
            for values in product(range(loss+1), repeat=4):
                if sum(values) != loss:
                    continue
                losses = tuple(dict(zip(dense, values)).get(r, 0) for r in range(5))
                mirror = ((1-s) % 5, tuple(losses[(1-r) % 5] for r in range(5)))
                if (s, losses) > mirror:
                    continue
                sizes = sorted(EXPECTED_COUNTS[LENGTHS[r]][losses[r]] for r in dense)
                cases.append((t, prod(sizes[:3]), s, losses, sizes))
    cases.sort()
    require([sum(c[0] == t for c in cases) for t in range(7)] == [0,0,0,2,7,20,40],
            "case count")
    require(sum(c[1] for c in cases) == EXPECTED_TRIPLES, "nominal triple count")
    return cases


def validate_mask(mask, size):
    require(0 <= mask < 1 << 117 and mask.bit_count() == size, "witness size or range")
    require(all(mask & ap != ap for ap in AP_MASKS), "witness contains a five-AP")


def run_case(index, case, lo, hi):
    t, _, s, losses, sizes = case
    size = {r: CAPACITIES[r]-losses[r] for r in range(5) if r != s}
    order = sorted(size, key=lambda r: EXPECTED_COUNTS[LENGTHS[r]][losses[r]]) + [s]
    a, b, c, d = [free_masks(LENGTHS[r], size[r]) for r in order[:4]]
    bits = packed_domain(LENGTHS[order[3]], size[order[3]])
    edges = np.array([[row[r] for r in order] for row in CROSSING], dtype=np.int64)
    require(0 <= lo < hi <= len(a), "empty or out-of-range shard")
    print(f"BEGIN case={index} t={t} s={s} losses={''.join(map(str,losses))} "
          f"A=[{lo},{hi})/{len(a)}", flush=True)
    before = monotonic()
    ai, bi, ci, f, selected, nq = scan(edges, a[lo:hi], b, c, bits, LENGTHS[s], t)
    elapsed = monotonic() - before
    if ai >= 0:
        fourth = next(int(m) for m in d if int(m) & f == 0)
        fibers = dict(zip(order, map(int, (a[lo+ai], b[bi], c[ci], fourth, selected))))
        mask = sum(1 << x for x in range(117) if (fibers[x % 5] >> (x // 5)) & 1)
        validate_mask(mask, 69)
        require(fibers[s].bit_count() == t, "wrong sparse size")
        print(f"FOUND case={index} witness={mask:#x}", flush=True)
        return True
    print(f"PASS case={index} A=[{lo},{hi})/{len(a)} triples={(hi-lo)*sizes[1]*sizes[2]} "
          f"individually_compatible={nq} seconds={elapsed:.3f}", flush=True)
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shards", nargs="*", help="CASE or CASE:START:STOP (zero-based A indices)")
    parser.add_argument("--start", type=int, default=1, help="first whole case (one-based, inclusive)")
    parser.add_argument("--end", type=int, default=69, help="last whole case (one-based, inclusive)")
    parser.add_argument("--shard-triples", type=int, help="target maximum nominal triples per logged shard")
    parser.add_argument("--list", action="store_true", help="list cases without scanning")
    args = parser.parse_args()
    require(args.shard_triples is None or args.shard_triples > 0, "shard-triples must be positive")
    numba.set_num_threads(1)
    cases = make_cases()
    print(f"Endpoint-free search: {len(cases)} cases, {EXPECTED_TRIPLES:,} dense triples.", flush=True)
    if args.list:
        for i, (t, triples, s, losses, sizes) in enumerate(cases, 1):
            print(f"{i:02d} t={t} s={s} losses={''.join(map(str,losses))} domains={sizes} triples={triples}")
        return
    preflight()
    if args.shards:
        require((args.start, args.end) == (1, 69), "select ranges or explicit shards separately")
        shards = [tuple(map(int, arg.split(":"))) for arg in args.shards]
    else:
        require(1 <= args.start <= args.end <= len(cases), "invalid case range")
        shards = [(i,) for i in range(args.start, args.end+1)]
    for shard in shards:
        require(len(shard) in (1, 3) and 1 <= shard[0] <= len(cases), "invalid shard")
        i = shard[0]
        case = cases[i-1]
        sizes = case[4]
        lo, hi = (0, sizes[0]) if len(shard) == 1 else shard[1:]
        require(0 <= lo < hi <= sizes[0], "invalid A range")
        block = hi-lo if args.shard_triples is None else max(1, args.shard_triples // prod(sizes[1:3]))
        for start in range(lo, hi, block):
            if run_case(i, case, start, min(start+block, hi)):
                return


if __name__ == "__main__":
    main()
