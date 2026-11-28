"""Enumerate selected six-site fiber cases, cheapest dense triple counts first."""
import argparse
from math import prod
from pathlib import Path
from time import monotonic

import verify_base as base


def make_cases():
    cases = []
    for sparse, losses in base.representative_cases(6):
        dense = [r for r in range(5) if r != sparse]
        sizes = [len(base.fiber_masks(base.LENGTHS[r], base.CAPACITIES[r] - losses[r], r < 2))
                 for r in dense]
        ordered = sorted(sizes)
        cases.append((prod(ordered[:3]), sparse, losses, ordered))
    return sorted(cases)


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--end", type=int, default=40)
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    base.numba.set_num_threads(1)
    cases = make_cases()
    base.require(len(cases) == 40, "unexpected orbit count")
    print(f"Six-site search: {len(cases)} cases, {sum(c[0] for c in cases):,} dense triples", flush=True)
    for i, (triples, sparse, losses, sizes) in enumerate(cases, 1):
        if not args.start <= i <= args.end:
            continue
        row = f"{i:02d}/40 s={sparse} losses={''.join(map(str, losses))} triples={triples} domains={sizes}"
        if args.list:
            print(row)
            continue
        started = monotonic()
        print("BEGIN", row, flush=True)
        mask = base.find_witness(sparse, 6, losses)
        if mask is not None:
            print(f"WITNESS {row} {mask:#x}", flush=True)
            return
        print(f"PASS {row} seconds={monotonic()-started:.3f}", flush=True)


if __name__ == "__main__":
    main()
