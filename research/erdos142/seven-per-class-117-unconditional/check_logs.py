"""Check complete endpoint-free 117-site replay logs without importing the search."""
import argparse
from collections import Counter, defaultdict
from itertools import product
from math import prod
from pathlib import Path
import re
from typing import NamedTuple


CAPACITIES = (17, 17, 16, 16, 16)
EXPECTED_TRIPLES = 51_326_139_063
BEGIN = re.compile(
    r"BEGIN case=(\d+) t=(\d+) s=(\d+) losses=(\d{5}) A=\[(\d+),(\d+)\)/(\d+)"
)
PASS = re.compile(
    r"PASS case=(\d+) A=\[(\d+),(\d+)\)/(\d+) triples=(\d+) "
    r"individually_compatible=(\d+) seconds=\d+(?:\.\d+)?"
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Case(NamedTuple):
    sparse_size: int
    triples: int
    sparse: int
    losses: tuple
    domains: tuple


def fiber_counts(length, minimum):
    """Count all internally AP-free subsets in one traversal, with either endpoint optional."""
    predecessors = [
        [sum(1 << (i - j * d) for j in range(1, 5))
         for d in range(1, i // 4 + 1)]
        for i in range(length)
    ]
    counts = [0] * (length + 1)

    def visit(i, mask, size):
        if size + length - i < minimum:
            return
        if i == length:
            counts[size] += 1
            return
        visit(i + 1, mask, size)
        for previous in predecessors[i]:
            if mask & previous == previous:
                return
        visit(i + 1, mask | (1 << i), size + 1)

    visit(0, 0, 0)
    return counts


def case_table():
    # Enumerate occupancies directly, including the fifth coordinate fixed by the total.
    canonical = set()
    raw_counts = Counter()
    for prefix in product(*(range(cap + 1) for cap in CAPACITIES[:4])):
        last = 69 - sum(prefix)
        if not 0 <= last <= CAPACITIES[-1]:
            continue
        occupancy = prefix + (last,)
        size = min(occupancy)
        if size > 6:
            continue
        require(size >= 3 and occupancy.count(size) == 1, f"unexpected occupancy {occupancy}")
        raw_counts[size] += 1
        sparse = occupancy.index(size)
        losses = tuple(0 if r == sparse else cap - occupancy[r]
                       for r, cap in enumerate(CAPACITIES))
        reflected = tuple(losses[(1 - r) % 5] for r in range(5))
        rep = min((sparse, losses), ((1 - sparse) % 5, reflected))
        canonical.add((size, *rep))

    require(raw_counts == {3: 3, 4: 14, 5: 38, 6: 80}, "incorrect occupancy totals")
    require(Counter(row[0] for row in canonical) == {3: 2, 4: 7, 5: 20, 6: 40},
            "incorrect reflection-orbit totals")
    sizes = {23: fiber_counts(23, 13), 24: fiber_counts(24, 14)}
    require(not any(sizes[23][17:]) and not any(sizes[24][18:]), "incorrect fiber capacity")
    cases = []
    for size, sparse, losses in canonical:
        domains = tuple(sorted(sizes[24 if r < 2 else 23][cap - losses[r]]
                               for r, cap in enumerate(CAPACITIES) if r != sparse))
        cases.append(Case(size, prod(domains[:3]), sparse, losses, domains))
    require(sum(c.triples for c in cases) == EXPECTED_TRIPLES, "incorrect dense triple total")
    return sorted(cases)


def check_logs(paths, cases):
    completed = defaultdict(list)
    counted = 0
    for path in paths:
        pending = None
        data = path.read_bytes()
        encoding = "utf-16" if data.startswith((b"\xff\xfe", b"\xfe\xff")) else "utf-8-sig"
        for number, line in enumerate(data.decode(encoding).splitlines(), 1):
            line = line.strip()
            where = f"{path}:{number}"
            if line.startswith("BEGIN"):
                match = BEGIN.fullmatch(line)
                require(match and pending is None, f"{where}: unexpected BEGIN")
                index, size, sparse, losses, lo, hi, length = match.groups()
                index, size, sparse, lo, hi, length = map(int, (index, size, sparse, lo, hi, length))
                require(1 <= index <= len(cases), f"{where}: unknown case {index}")
                case = cases[index - 1]
                require((size, sparse, tuple(map(int, losses)), length) ==
                        (case.sparse_size, case.sparse, case.losses, case.domains[0]),
                        f"{where}: incorrect case descriptor")
                require(0 <= lo < hi <= length, f"{where}: invalid shard")
                pending = (index, lo, hi, length)
            elif line.startswith("PASS"):
                match = PASS.fullmatch(line)
                require(match, f"{where}: malformed PASS")
                index, lo, hi, length, triples, qualified = map(int, match.groups())
                require(pending == (index, lo, hi, length), f"{where}: PASS without matching BEGIN")
                case = cases[index - 1]
                require(triples == (hi - lo) * case.domains[1] * case.domains[2]
                        and 0 <= qualified <= triples, f"{where}: invalid triple count")
                completed[index].append((lo, hi))
                counted += triples
                pending = None
            elif line.startswith(("FOUND", "WITNESS", "VERIFIED witness")):
                raise ValueError(f"{where}: the replay reports a witness")
        require(pending is None, f"{path}: incomplete shard")
    for index, case in enumerate(cases, 1):
        next_start = 0
        for lo, hi in sorted(completed[index]):
            require(lo == next_start, f"case {index}: gap or overlap at {next_start}")
            next_start = hi
        require(next_start == case.domains[0], f"case {index}: missing shard at {next_start}")
    require(counted == EXPECTED_TRIPLES, "incomplete dense triple coverage")
    return counted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", metavar="LOG", type=Path, nargs="+")
    args = parser.parse_args()
    cases = case_table()
    triples = check_logs(args.logs, cases)
    print(f"Verified {len(cases)} cases and {triples:,} dense triples with no endpoint assumptions.")


if __name__ == "__main__":
    main()
