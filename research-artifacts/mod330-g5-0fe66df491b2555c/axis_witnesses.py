"""Find a short cover of all eight-odd axis profiles, with explicit witnesses."""
from itertools import combinations
from pathlib import Path
import json

from one_even_profiles import AXES, MODULUS

VALUES = (0,) + AXES


def indices(mask):
    return (i for i in range(len(VALUES)) if mask & (1 << i))


def collision(mask):
    for anchor in indices(mask):
        fibers = {0: [0]}
        for i in indices(mask ^ (1 << anchor)):
            weight = (VALUES[i] - VALUES[anchor]) % MODULUS
            fresh = {}
            for r, prior in fibers.items():
                fresh[(r + weight) % MODULUS] = [s | (1 << i) for s in prior]
            for r, extra in fresh.items():
                row = fibers.setdefault(r, [])
                row.extend(extra)
                if len(row) >= 4:
                    support = 1 << anchor
                    for part in row[:4]:
                        support |= part
                    return support, anchor, tuple(row[:4])
    return None


def check(witness):
    used, a, parts = witness
    assert len(set(parts)) == len(parts) == 4
    assert used & (1 << a) and all((s & ~used) == 0 and (s >> a) % 2 == 0 for s in parts)
    assert len({sum(VALUES[i] - VALUES[a] for i in indices(s)) % MODULUS for s in parts}) == 1


def cover():
    family = [3 + sum(1 << i for i in selected)
              for selected in combinations(range(2, len(VALUES)), 7)]
    witnesses = {}
    for size in range(4, 9):
        for selected in combinations(range(len(VALUES)), size):
            m = sum(1 << i for i in selected)
            if any((m & used) == used for used in witnesses):
                continue
            w = collision(m)
            if w:
                check(w)
                witnesses[w[0]] = w
    coverages = {s: sum(1 << k for k, m in enumerate(family) if (s & m) == s)
                 for s in witnesses}
    remaining = (1 << len(family)) - 1
    chosen = []
    while remaining:
        s = max(coverages, key=lambda s: (coverages[s] & remaining).bit_count())
        hits = coverages.pop(s)
        if not (hits & remaining):
            raise ValueError('not a complete cover')
        chosen.append(witnesses[s])
        remaining &= ~hits
    for w in chosen[::-1]:
        others = set(t[0] for t in chosen if t != w)
        if all(any((s & m) == s for s in others) for m in family):
            chosen.remove(w)
    assert all(any(m & s == s for s, _, _ in chosen) for m in family)
    return {'modulus': MODULUS, 'axisValues': VALUES, 'profiles': len(family),
            'witnesses': sorted(chosen), 'witnessCount': len(chosen)}


if __name__ == '__main__':
    data = cover()
    out = Path(__file__).with_name('axis-audit') / 'witnesses.json'
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(data, separators=(',', ':')) + '\n', encoding='utf-8')
    print(f"{data['witnessCount']} four-subset witnesses cover {data['profiles']} profiles")
