"""Check a set of omitted integers against every distinct increasing k-term AP on [1,n]."""

import argparse
from collections import Counter
from pathlib import Path


def check(n, k, holes):
    if n < 1 or k < 2:
        raise ValueError("The interval length must be positive and k must be at least two.")
    removed = set(holes)
    if len(removed) != len(holes):
        raise ValueError("An omitted integer was supplied more than once.")
    if any(x < 1 or x > n for x in removed):
        raise ValueError("Omitted integers must belong to [1,n].")

    hit_counts = Counter()
    missed = []
    for step in range(1, (n - 1) // (k - 1) + 1):
        for start in range(1, n - (k - 1) * step + 1):
            progression = range(start, start + k * step, step)
            hits = sum(point in removed for point in progression)
            hit_counts[hits] += 1
            if hits == 0:
                missed.append((start, step))
    return hit_counts, missed


def report(label, n, k, holes):
    counts, missed = check(n, k, holes)
    print(f"{label} | n={n} k={k} holes={len(holes)} remaining={n-len(holes)}")
    print(f"  all={counts.total()} hit={counts.total()-len(missed)} missed={len(missed)}")
    if missed:
        print(f"  first uncovered (start, step): {missed[:8]}")
    return not missed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int)
    parser.add_argument("--k", type=int)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--holes", type=int, nargs="*")
    group.add_argument("--holes-file", type=Path, help="Integers separated by commas or whitespace")
    args = parser.parse_args()
    if args.n is not None or args.k is not None or args.holes is not None or args.holes_file:
        if args.n is None or args.k is None or (args.holes is None and not args.holes_file):
            parser.error("Supply --n, --k, and either --holes or --holes-file.")
        holes = args.holes
        if args.holes_file:
            holes = list(map(int, args.holes_file.read_text().replace(",", " ").split()))
        return int(not report("Candidate", args.n, args.k, holes))

    p = 37
    k = p + 2
    n = p * (p + 1) + 2
    published = [j * p + 1 for j in range(1, p + 1)] + [n]
    first_ok = report("Published lower construction, reflected", n, k, published)
    report("Same holes on the larger interval", n + 1, k, published)
    extension_ok = report("Endpoint also omitted", n + 1, k, published + [n + 1])
    return int(not (first_ok and extension_ok))


if __name__ == "__main__":
    raise SystemExit(main())
