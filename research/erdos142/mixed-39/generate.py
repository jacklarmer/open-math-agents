"""Encode holes meeting every k-term AP, with at most B holes in total.

For each selected step, disjoint k-blocks bound the hole counts in each
residue class. In a prefix of length i, floor(i/k) holes are forced.
The remaining suffix and other classes supply an upper bound on that prefix.
We propagate the exact unary prefix counts between these bounds. Step 1
enforces the global cardinality limit, regardless of which extra steps are used.
"""

import argparse
import tempfile
from pathlib import Path
from shutil import copyfileobj


def neg(lit):
    return not lit if isinstance(lit, bool) else -lit


def generate(n, k, budget, slack, path):
    nvar, nclauses, nap = n, 0, 0
    selected = []
    with tempfile.TemporaryFile("w+t", encoding="ascii", newline="\n") as body:
        def clause(*literals):
            nonlocal nclauses
            if any(lit is True for lit in literals):
                return
            row = [str(lit) for lit in literals if lit is not False]
            body.write(" ".join(row + ["0"]) + "\n")
            nclauses += 1

        for d in range(1, (n-1)//(k-1)+1):
            for a in range(1, n-(k-1)*d+1):
                clause(*range(a, a+k*d, d))
                nap += 1

        for d in range(1, (n-1)//(k-1)+1):
            lengths = [(n-r)//d+1 for r in range(1, d+1)]
            base = sum(length//k for length in lengths)
            if d > 1 and budget-base > slack:
                continue
            selected.append(d)
            for r, length in enumerate(lengths, 1):
                cap = budget - base + length//k
                previous = {}
                previous_low = previous_high = 0
                for i in range(1, length+1):
                    x = r+(i-1)*d
                    low = i//k
                    high = min(i, cap-(length-i)//k)
                    if high < low:
                        clause()
                        break
                    current = {}
                    for q in range(low+1, high+1):
                        nvar += 1
                        current[q] = nvar
                    def lookup(row, floor, q):
                        return True if q <= floor else row.get(q, False)
                    for q in range(min(previous_low,low)+1, max(previous_high+1,high)+1):
                        z = lookup(current,low,q)
                        a = lookup(previous,previous_low,q)
                        b = lookup(previous,previous_low,q-1)
                        clause(neg(a), z)
                        clause(neg(b), -x, z)
                        clause(neg(z), a, x)
                        clause(neg(z), a, b)
                    previous = current
                    previous_low, previous_high = low, high
        body.seek(0)
        with path.open("w", encoding="ascii", newline="\n") as output:
            output.write(f"p cnf {nvar} {nclauses}\n")
            copyfileobj(body, output)
    return nvar, nclauses, nap, selected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--n", type=int, default=1409)
    parser.add_argument("--k", type=int, default=39)
    parser.add_argument("--budget", type=int, default=38)
    parser.add_argument("--slack", type=int, default=4)
    args = parser.parse_args()
    print(generate(args.n,args.k,args.budget,args.slack,args.file))
