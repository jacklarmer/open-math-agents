# A four-cycle and three odd directed cycles

Write `C_m` for a coherently oriented directed cycle on `m` vertices. For any three odd integers `a, b, c ≥ 3`, including repeated lengths, the disjoint union `C_4 + C_a + C_b + C_c` admits a bijection from its vertices to the integers from zero through `a + b + c + 3` such that all signed head-minus-tail differences are distinct. Adding one to each vertex label gives the convention of Hertz and Picouleau. [Original article](https://arxiv.org/abs/1908.11300)

### Extending a marked cycle

Suppose a graph has a valid labeling on `0, …, N−1` and contains an arc with endpoints 0 and 1. Replace the arc from 0 to 1 by the path

    0, N, N+1, 1.

Use the reversed path for the opposite orientation. The signed unit difference survives. The two additional differences are `N` and `−N`, both outside the old range. The new arc with unit difference joins the two highest labels.

When the marked arc instead joins the highest labels `N−2` and `N−1`, shift all labels up two. Replace the arc from `N` to `N+1` by the following path, reversing it when needed.

    N, 0, 1, N+1.

This restores a low marked pair and adds the same two signed differences. Alternating the two operations increases the marked cycle length by any even amount and preserves every previously omitted difference of magnitude less than `N`.

A second operation applies when an arc joins 0 to `N−1`. Shift all old labels up two, then replace the shifted arc from 2 to `N+1` by

    2, N+2, 1, N+3, 0, N+1.

Again use the reversed path for the opposite orientation. In the displayed orientation the five differences are `N, −(N+1), N+2, −(N+3), N+1`. They are distinct, and their magnitudes exceed those of all old arcs. The four inserted labels are exactly those left unoccupied by the shift. The arc between 0 and `N+3` joins the new extreme labels, so this operation can be repeated.

### An odd cycle omitting both signed unit differences

For every odd `N ≥ 9` the cycle `C_N` has a labeling omitting both signed unit differences. The following cyclic vertex orders are seeds for lengths 9 and 11.

    0, 8, 2, 6, 4, 1, 7, 3, 5
    0, 10, 1, 5, 2, 9, 4, 7, 3, 8, 6

Direct subtraction, including the closing arc, verifies both claims. Each seed contains an arc between the extreme labels. The four-vertex operation therefore gives both odd residue classes modulo four.

### Adding the other components

Suppose the longest odd cycle has length `N ≥ 9` and use the preceding labeling. Shift it up one, then adjoin the triangle in cyclic order `(0, N+1, N+2)`. Its signed differences are `N+1, 1, −(N+2)`. The combined labeling still omits `−1`. The triangle contains the highest pair of consecutive labels, so use the two-vertex operation to lengthen it to one of the other two desired odd lengths. The resulting graph on `M` vertices continues to omit `−1`.

Shift its labels up three, occupying `3, …, M+2`. Adjoin the reversals of the following cycles.

    (0, M+3, 2, M+4)
    (1, M+5, M+6)

In the displayed orientations the differences are, respectively,

    M+3, −(M+1), M+2, −(M+4)
    M+4, 1, −(M+5).

Reversing both cycles negates all seven differences. They remain distinct, and the only one in the old range is the formerly omitted `−1`. These cycles occupy the seven unused vertex labels. The triangle contains the two highest labels, so lengthen it by the two-vertex operation to the last required odd length. This leaves the four-cycle intact.

If the largest odd length is less than nine, the sorted lengths are one of ten triples drawn from 3, 5 and 7. The explicit witnesses list each component in cyclic order. One can verify each by checking its vertex labels and subtracting along every arc, including the closing arc. [Finite witnesses](three_odd_small.json)

The accompanying program constructs the labelings and checks their vertex sets, cycle lengths and signed differences. Its regression run covers all 2,600 sorted triples of odd lengths from 3 through 49 and four larger triples. This is an independent construction of a subfamily of the Hertz–Picouleau conjecture. [Constructor and verifier](three_odd.py)
