"""Verify that every real AP cover of size at most B gives a model of a supplied DIMACS file.

For a fixed step d, each residue chain is split into a prefix and suffix.
Every complete k-block requires a hole. Thus the prefix count is at least
floor(prefix/k). Subtract the forced counts in the suffix and in every other
chain from B to get its upper bound. Each auxiliary is interpreted as one
threshold on this real count. Each stored non-AP clause is checked on all
locally compatible prefix counts and choices of the next hole.
"""

import argparse
from pathlib import Path


def audit(path, n, k, budget, slack):
    # The order specifies an interpretation of DIMACS variables. No clauses
    # are generated from that interpretation; the clauses come from the file.
    variables = [None] * (n + 1)
    bounds = {}
    for d in range(1, (n - 1) // (k - 1) + 1):
        lengths = {r: len(range(r, n + 1, d)) for r in range(1, d + 1)}
        required = sum(length // k for length in lengths.values())
        if d != 1 and budget - required > slack:
            continue
        for r, length in lengths.items():
            elsewhere = required - length // k
            for i in range(length + 1):
                low = i // k
                high = min(i, budget - elsewhere - (length - i) // k)
                bounds[d, r, i] = low, high
                for q in range(low + 1, high + 1):
                    variables.append((d, r, i, q))

    aps = set()
    row_count = 0
    with path.open(encoding="ascii") as f:
        lines = (s.strip() for s in f if s.strip() and not s.startswith("c"))
        banner, kind, nv, nc = next(lines).split()
        if (banner, kind) != ("p", "cnf") or int(nv) != len(variables) - 1:
            raise ValueError("Unexpected variable count or DIMACS header")
        for row_count, line in enumerate(lines, 1):
            literals = list(map(int, line.split()))
            if not literals or literals.pop() != 0 or not all(0 < abs(x) <= int(nv) for x in literals):
                raise ValueError(f"Bad DIMACS row {row_count}")
            auxiliary = [variables[abs(x)] for x in literals if abs(x) > n]
            primary = {abs(x) for x in literals if abs(x) <= n}
            if not auxiliary:
                if len(literals) != k:
                    raise ValueError(f"Non-progression row {row_count}")
                seq = sorted(literals)
                step = seq[1] - seq[0]
                if seq[0] < 1 or step < 1 or seq != list(range(seq[0], seq[0] + k * step, step)):
                    raise ValueError(f"Invalid progression at {row_count}")
                aps.add((seq[0], step))
                continue
            d, r = auxiliary[0][:2]
            if any(v[:2] != (d, r) for v in auxiliary) or len(primary) > 1:
                raise ValueError(f"Not a local counting clause at {row_count}")
            indices = [v[2] for v in auxiliary]
            if primary:
                point = next(iter(primary))
                if point < r or (point - r) % d:
                    raise ValueError(f"Wrong residue at {row_count}")
                last = (point - r) // d + 1
            else:
                last = max(indices)
            if last < 1 or any(i not in (last - 1, last) for i in indices):
                raise ValueError(f"Wrong prefix change at {row_count}")
            prior_lo, prior_hi = bounds[d, r, last - 1]
            next_lo, next_hi = bounds[d, r, last]
            for prior in range(prior_lo, prior_hi + 1):
                for bit in (0, 1):
                    after = prior + bit
                    if not next_lo <= after <= next_hi:
                        continue
                    for literal in literals:
                        if abs(literal) <= n:
                            truth = bool(bit)
                        else:
                            _, _, i, q = variables[abs(literal)]
                            truth = (after if i == last else prior) >= q
                        if truth == (literal > 0):
                            break
                    else:
                        raise ValueError(f"Row {row_count} fails at prior={prior}, next bit={bit}")
        if row_count != int(nc):
            raise ValueError("Wrong clause count")
    expected = sum(max(0, n - (k - 1) * d) for d in range(1, n + 1))
    if len(aps) != expected:
        raise ValueError(f"Only {len(aps)} of {expected} distinct progressions encoded")
    return len(variables) - 1, row_count, len(aps)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimacs", type=Path)
    parser.add_argument("--n", type=int, default=1409)
    parser.add_argument("--k", type=int, default=39)
    parser.add_argument("--budget", type=int, default=38)
    parser.add_argument("--slack", type=int, default=4)
    args = parser.parse_args()
    nv, nc, nap = audit(args.dimacs, args.n, args.k, args.budget, args.slack)
    print(f"Cover-to-model audit passed for {nv} variables, {nc} clauses and {nap} distinct progressions.")
