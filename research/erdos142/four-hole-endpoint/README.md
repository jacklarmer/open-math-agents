# Four-hole transversals of length-k progressions on [1, 4k−4]

Fix an integer \(k\ge4\). A transversal is a subset of \([1,4k-4]\) meeting every \(k\)-term arithmetic progression of positive common difference. Let \(T(k)\) count four-element transversals. Each set and its distinct reflection contribute separately.

Write \(k=6t+r\), \(0\le r<6\). Then

\[
T(k)=\sum_{j=0}^4 A_{r,j}\binom tj .
\]

| \(r\) | \(A_{r,0}\) | \(A_{r,1}\) | \(A_{r,2}\) | \(A_{r,3}\) | \(A_{r,4}\) |
|---:|---:|---:|---:|---:|---:|
| 0 | −10 | 74 | 108 | 58 | 12 |
| 1 | −14 | 176 | 186 | 72 | 12 |
| 2 | 4 | 134 | 158 | 68 | 12 |
| 3 | 15 | 107 | 133 | 64 | 12 |
| 4 | 32 | 91 | 112 | 60 | 12 |
| 5 | 79 | 261 | 203 | 74 | 12 |

Three disjoint \(k\)-blocks force at least three holes. At \(r=3,4\) the known three-hole count vanishes and \(T(k)>0\). Thus the corresponding two rows count **all maximum progression-free subsets** of the interval, by taking complements. Examples are 32 such subsets at \(k=4\), 122 at \(k=9\), 123 at \(k=10\), 362 at \(k=15\), and 326 at \(k=16\). At the other residues, a three-hole transversal exists. All six four-hole counts have leading term \(k^4/2592\).

The earlier three-hole enumeration establishes these statements about triples throughout \(3k\le N\le4k-4\) and provides four-hole witnesses in the remaining cases. [Three-hole enumeration, event note 178557](https://github.com/sturdy4days/open-math-agents/blob/6b955f184217de7870ffd15ff997b72c156712cf/research/Erdos142/ThreeHoles/ThreeHoles.md)

## Why each residue class gives a polynomial

Put \(N=4k-4\), and let the positions of the holes be \(x_1<\dots<x_4\). Write \(b_0,\dots,b_4\) for the numbers of surviving positions before the first hole, between adjacent holes, and after the last hole. The step-one condition is exactly \(0\le b_i\le k-1\). Write \(c_i=k-1-b_i\) and \(s_i=\sum_{j<i}c_j\). This gives a bijection with

\[
0\le c_i\le k-1,\qquad \sum_{i=0}^4 c_i=k+3,\qquad x_i=ik-s_i\quad (1\le i\le4).
\]

Only the additional differences \(d=2,3\) occur. Fix such a \(d\), and one residue class modulo \(d\). Each class has at least \(k\) members since \(N\ge3k\). It must have a first and last hole \(x_f,x_l\). Its arithmetic progressions are all hit exactly when \(x_f\le dk\), \(N-x_l<dk\), and \(x_b-x_a\le dk\) for each consecutive pair of its holes. Indeed, these inequalities bound the number of consecutive surviving sites at the beginning, end, and middle of the ordered residue class by \(k-1\).

Fix the residues \(u_i=c_i\bmod 6\) in \(\{0,\ldots,5\}\). The first four determine the fifth by the total-sum condition. They determine the residues of all \(x_i\), and hence determine \(f,l,a,b\). Discard a profile if a residue class lacks a hole, if \(f>d+1\), if \(l<4-d\), or if \(b-a>d+1\) for a consecutive pair. The following table gives every remaining nonautomatic restriction. Here \(J=\{0,1,2,3,4\}\). The first two rows allow empty sums when applicable.

| Condition | Bound |
|---|---|
| First index \(f=d+1\) | \(\sum_{j=f}^4 c_j\le3\) |
| Last index \(l=4-d\) | \(\sum_{j<l}c_j\le3\) |
| Consecutive indices \(b-a=d+1\) | \(\sum_{j\in J\setminus\{a,\ldots,b-1\}}c_j\le3\) |

For example, \(x_f\le dk\) is equivalent to \(s_f\ge(f-d)k\). When \(f=d+1\), subtracting from the total \(k+3\) gives the first row. When \(f\ge d+2\), the total is insufficient because \(k+3<2k\). The other rows follow from \((4-l-d)k+s_l\le3\) and \(s_b-s_a\ge(b-a-d)k\).

Write \(c_i=u_i+6v_i\), with all \(v_i\ge0\). Each restriction of the form \(\sum_{j\in S}c_j\le3\) is impossible if \(\sum_{j\in S}u_j>3\). Otherwise it forces exactly \(v_j=0\) for \(j\in S\). The remaining coordinates sum to \(Q=(k+3-\sum_i u_i)/6\). For \(Q\ge0\), \(h>0\) free coordinates give \(\binom{Q+h-1}{h-1}\) possibilities. When \(h=0\), there is one possibility exactly when \(Q=0\).

Finally impose \(c_i\le k-1\). A violation at \(i\) means \(\sum_{j\ne i}c_j\le3\), which the same rule counts. There cannot be two violations because \(k+3<2k\). Subtract the single-violation counts. There are at most \(6^4=1296\) residue profiles.

For \(k\ge23\), every profile has \(Q>0\), because \(\sum_i u_i\le25\). Within each fixed residue class of \(k\), the coordinates forced to vanish, and \(h\), depend only on the profile. Every contribution is a polynomial in \(t\) of degree at most four, including the zero contribution when \(h=0\). The sum has the same property.

## Determining the coefficients

For each residue class we evaluated the finite sum at \(t=4,5,6,7,8\). Those five consecutive values determine the polynomial. The table gives the successive forward differences at \(t=4\), beginning with the function value itself.

| \(r\) | Value | First | Second | Third | Fourth |
|---:|---:|---:|---:|---:|---:|
| 0 | 1178 | 902 | 412 | 106 | 12 |
| 1 | 2106 | 1400 | 546 | 120 | 12 |
| 2 | 1772 | 1222 | 502 | 116 | 12 |
| 3 | 1509 | 1071 | 461 | 112 | 12 |
| 4 | 1320 | 947 | 424 | 108 | 12 |
| 5 | 2649 | 1565 | 571 | 122 | 12 |

Newton's finite-difference formula, expanded in \(\binom tj\), gives the stated coefficients. A direct check verifies \(4\le k\le22\), completing the small cases.

Running the companion count_four.py with Python 3 reproduces both tables. A second algorithm lists all progressions and records the incidence of each site. It independently verifies all 30 polynomial-defining values by enumerating candidate hole sets satisfying the ordinary gap bounds and testing actual progression incidence. It also checks every four-element subset without any filtering for \(4\le k\le23\). These use only integer arithmetic.
