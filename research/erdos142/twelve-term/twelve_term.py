"""Verify the witnesses or generate the CNF for the square-interval bound."""
import argparse


WITNESSES = {
    137: (10, 22, 23, 29, 36, 48, 49, 50, 52, 63, 74, 75, 85, 96, 101, 107, 118, 129),
    143: (10, 21, 27, 32, 43, 54, 65, 75, 76, 80, 92, 95, 96, 98, 109, 111, 116, 123, 132),
    144: (12, 23, 34, 45, 50, 56, 65, 67, 73, 78, 79, 82, 92, 97, 107, 110, 111, 112, 124, 133),
}

KULLMANN = [(123, 11), (124, 12), (125, 13), (126, 14),
            (127, 15), (129, 16), (130, 17), (133, 18)]


def progressions(n):
    for d in range(1, (n-1)//11 + 1):
        for a in range(1, n-11*d + 1):
            yield range(a, a + 12*d, d)


def check_witnesses():
    for n, witness in WITNESSES.items():
        marked = set(witness)
        assert len(marked) == len(witness) and marked <= set(range(1, n+1))
        aps = list(progressions(n))
        assert all(not marked.isdisjoint(ap) for ap in aps)
        print(f"{len(marked)} points meet all {len(aps)} progressions on [1,{n}].")


def generate(n, cap):
    def s(i, j):
        return n + (i-1)*cap + j

    def interval(start, end, required):
        yield [s(end, required)]
        for j in range(1, min(start, cap) + 1):
            if j+required <= cap:
                yield [-s(start, j), s(end, j+required)]
            else:
                yield [-s(start, j)]

    for ap in progressions(n):
        yield list(ap)
    for i in range(1, n+1):
        yield [-i, s(i, 1)]
        for j in range(1, min(i-1,cap)+1):
            yield [-s(i-1, j), s(i, j)]
            if j < cap:
                yield [-i, -s(i-1, j), s(i, j+1)]
            else:
                yield [-i, -s(i-1, j)]
    for i in range(n+1):
        for m in range(1, (n-i)//12+1):
            yield from interval(i, i+12*m, m)
    for width, required in KULLMANN:
        for i in range(n-width+1):
            yield from interval(i, i+width, required)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cnf", help="write the formula for 18 marks on [1,144]")
    args = parser.parse_args()
    check_witnesses()
    if args.cnf:
        clauses = list(generate(144, 18))
        with open(args.cnf, "w", encoding="ascii", newline="\n") as f:
            print("p cnf", 144*(18+1), len(clauses), file=f)
            for clause in clauses:
                print(*clause, 0, file=f)


if __name__ == "__main__":
    main()
