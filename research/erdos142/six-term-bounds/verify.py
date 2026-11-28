"""Check all binary masks by enumerating every admissible pair (start, difference)."""

import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_rows(name):
    with (HERE / name).open(encoding="utf-8", newline="") as source:
        return [{k: int(v) for k, v in row.items()} for row in csv.DictReader(source)]


def verify_mask(n, size, mask):
    if not mask > 0 or mask & 1 or mask.bit_length() > n + 1:
        raise ValueError(f"mask has bits outside [1,{n}]")
    points = {i for i in range(1, n + 1) if mask & (1 << i)}
    if len(points) != size:
        raise ValueError(f"incorrect size for n={n}")
    total = 0
    for d in range(1, (n - 1) // 5 + 1):
        for a in range(1, n - 5 * d + 1):
            total += 1
            if all(a + j * d in points for j in range(6)):
                raise ValueError(f"forbidden progression at n={n}, a={a}, d={d}")
    return total


def window_bound(baseline, n):
    best = 0
    for row in baseline:
        m, size, mask = row["n"], row["size"], row["mask"]
        if m <= n:
            best = max(best, size)
            continue
        keep = (1 << (n + 1)) - 2
        for shift in range(m - n + 1):
            best = max(best, ((mask >> shift) & keep).bit_count())
    return best


baseline = read_rows("baseline.csv")
improvements = read_rows("witnesses.csv")
assert [r["n"] for r in baseline] == list(range(160, 311))
assert [r["n"] for r in improvements] == sorted({r["n"] for r in improvements})
for row in baseline:
    verify_mask(row["n"], row["size"], row["mask"])

checked = 0
for row in improvements:
    n, size = row["n"], row["size"]
    checked += verify_mask(n, size, row["mask"])
    assert baseline[n - 160]["size"] == row["published_size"]
    assert window_bound(baseline, n) == row["best_published_window"]
    assert size > row["best_published_window"]
print(f"{len(improvements)} improved lower bounds, {checked} progressions checked.")
print(f"Largest increase over the best baseline window: {max(r['size'] - r['best_published_window'] for r in improvements)}.")
