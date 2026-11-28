"""Count all 4-point transversals of the k-term APs in [1,4k-4]."""

from itertools import combinations, product
from math import comb


INDICES = set(range(5))
COEFFICIENTS = (
    (-10, 74, 108, 58, 12),
    (-14, 176, 186, 72, 12),
    (4, 134, 158, 68, 12),
    (15, 107, 133, 64, 12),
    (32, 91, 112, 60, 12),
    (79, 261, 203, 74, 12),
)


def ways(total, fixed):
    dimensions = 5 - len(fixed)
    if total < 0:
        return 0
    if dimensions == 0:
        return int(total == 0)
    return comb(total + dimensions - 1, dimensions - 1)


def exact(k):
    assert k >= 4
    size = k + 3
    answer = 0
    for low in product(range(6), repeat=4):
        residues = (*low, (size - sum(low)) % 6)
        quotient = (size - sum(residues)) // 6
        if quotient < 0:
            continue
        hole_residues = [(i*k - sum(low[:i])) % 6 for i in range(1,5)]
        small = []
        rejected = False
        for step in (2,3):
            for residue in range(step):
                matches = [i for i,z in enumerate(hole_residues,1) if z%step == residue]
                if not matches or matches[0] > step+1 or matches[-1] < 4-step:
                    rejected = True
                    break
                if matches[0] == step+1:
                    small.append(set(range(matches[0],5)))
                if matches[-1] == 4-step:
                    small.append(set(range(matches[-1])))
                for first, second in zip(matches,matches[1:]):
                    if second-first > step+1:
                        rejected = True
                    elif second-first == step+1:
                        small.append(INDICES - set(range(first,second)))
        if rejected or any(sum(residues[j] for j in group) > 3 for group in small):
            continue
        fixed = set().union(*small)
        answer += ways(quotient, fixed)
        for j in INDICES:
            others = INDICES - {j}
            if sum(residues[t] for t in others) <= 3:
                answer -= ways(quotient, fixed | others)
    return answer


def incidence_masks(k):
    n = 4*k-4
    point_masks = [0]*n
    num_aps = 0
    for d in range(1, (n-1)//(k-1)+1):
        for start in range(n-(k-1)*d):
            for j in range(k):
                point_masks[start+d*j] |= 1 << num_aps
            num_aps += 1
    full = (1<<num_aps)-1
    return point_masks, full


def brute(k, holes=4):
    point_masks, full = incidence_masks(k)
    if holes == 3:
        return sum((a|b|c) == full for a,b,c in combinations(point_masks,3))
    return sum((a|b|c|d) == full for a,b,c,d in combinations(point_masks,4))


def direct(k):
    """Enumerate ordered holes with feasible step-one gaps and test every AP."""
    masks, full = incidence_masks(k)
    n = len(masks)
    count = 0
    for a in range(1,k+1):
        for b in range(max(a+1,n-3*k+1),a+k+1):
            ab = masks[a-1] | masks[b-1]
            for c in range(max(b+1,n-2*k+1),min(b+k,n-1)+1):
                abc = ab | masks[c-1]
                count += sum((abc | masks[d-1]) == full
                             for d in range(max(c+1,n-k+1),min(c+k,n)+1))
    return count


def coefficients(seq):
    terms = []
    while seq:
        terms.append(seq[0])
        seq = [b-a for a,b in zip(seq,seq[1:])]
    return terms


def binomial_basis(t,j):
    z = 1
    for i in range(j):
        z = z*(t-i)//(i+1)
    return z


if __name__ == '__main__':
    for residue in range(6):
        reference = [exact(6*t+residue) for t in range(4,9)]
        cs = coefficients(reference)
        assert [direct(6*t+residue) for t in range(4,9)] == reference
        def evaluate(t):
            return sum(c*binomial_basis(t-4,j) for j,c in enumerate(cs))
        at_zero = coefficients([evaluate(t) for t in range(5)])
        assert tuple(at_zero) == COEFFICIENTS[residue]
        print(residue, 'forward differences at t=4:', cs, 'at t=0:', at_zero, flush=True)
        for k in range(4,100):
            if k%6 == residue:
                assert exact(k)==evaluate(k//6), (k, exact(k), evaluate(k//6))
    for k in range(4,24):
        three, four = brute(k,3), brute(k)
        print('independent enumeration', k, three, four, flush=True)
        assert four == direct(k) == exact(k)
