# Twelve-term arithmetic progressions in intervals of length 135 through 144

Let τ(N) be the minimum number of points that meet every twelve-term arithmetic progression of positive common difference in [1,N]. Its complement gives the extremal function in Erdős problem 142 by r₁₂(N) = N − τ(N). Oliver Kullmann’s public k = 12 table stops at N = 134 and gives τ(133) = τ(134) = 18. The statements below extend that table. An independent check of publication priority is still open. [Kullmann’s table](https://github.com/OKullmann/oklibrary/blob/92cc7f546893de79295e554d9eecbfdbf660de0f/Experimentation/Investigations/RamseyTheory/VanderWaerdenProblems/Transversals/plans/Datak12.hpp) · [Erdős problem 142](https://www.erdosproblems.com/142)

| N | τ(N) | r₁₂(N) |
|---|---|---|
| 135 | 18 | 117 |
| 136 | 18 | 118 |
| 137 | 18 | 119 |
| 138 through 143 | 18 or 19 | N−19 or N−18 |
| 144 | 19 or 20 | 124 or 125 |

The interval of length 144 is the next square case after the exact numerical values through n = 11 in Timothy Chow’s 2014 reply to Bernard Vignes. The square problem asks how many points suffice to hit every n-term progression in [1,n²]. [Vignes’s question and Chow’s computation](https://mathoverflow.net/questions/181649/list-of-integers-without-any-arithmetic-progression-of-n-terms)

## Witnesses

On [1,137], the following 18 points hit all 786 progressions.

    10 22 23 29 36 48 49 50 52 63 74 75 85 96 101 107 118 129

Restricting this set to [1,135] or [1,136] preserves coverage. Every one of these three intervals contains [1,133], whose minimum is 18. This proves the three exact values.

On [1,143], the following 19 points hit all 858 progressions.

    10 21 27 32 43 54 65 75 76 80 92 95 96 98 109 111 116 123 132

On [1,144], the following 20 points hit all 871 progressions, including the unique progression of step 13.

    12 23 34 45 50 56 65 67 73 78 79 82 92 97 107 110 111 112 124 133

## Why 18 points cannot suffice on [1,144]

In the Boolean formula, xᵢ specifies whether i is marked. Each twelve-term progression supplies a clause that requires at least one of its terms to be marked. For the prefix [1,i], the auxiliary variable sᵢⱼ represents the proposition that at least j of its points are marked. Clauses propagate these lower counts from one prefix to the next and disallow a further mark after the running total reaches 18.

Every interval of length 12m contains m disjoint twelve-term progressions, so a translation of such an interval must contain at least m marked points. The following stronger minimum counts come from Kullmann’s table. For each listed length, the formula applies its lower bound to every interval of that length. [Original data](https://github.com/OKullmann/oklibrary/blob/92cc7f546893de79295e554d9eecbfdbf660de0f/Experimentation/Investigations/RamseyTheory/VanderWaerdenProblems/Transversals/plans/Datak12.hpp)

| Length | 123 | 124 | 125 | 126 | 127 | 129 | 130 | 133 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |

If a hitting set of at most 18 points existed, assigning xᵢ from its membership and sᵢⱼ from its actual prefix counts would satisfy every clause. CaDiCaL 2.1.2 returned UNSAT on this formula. A separate streaming verifier checked the reverse-unit-propagation derivation of every added clause through the empty clause, for 2,097,266 additions. This proves the bound τ(144) ≥ 19 using the eight cited finite lower bounds.

## Reproducing the check

`twelve_term.py` requires only Python’s standard library. Run the following commands with CaDiCaL and LRAT-TRIM on the executable path. The script first checks every witness against every progression, then reconstructs the formula. LRAT-TRIM independently checks the generated proof and prints `s VERIFIED` on success. [CaDiCaL](https://github.com/arminbiere/cadical) · [LRAT-TRIM](https://github.com/arminbiere/lrat-trim)

    python twelve_term.py --cnf square.cnf
    cadical --unsat --lrat -n square.cnf square.lrat
    lrat-trim --no-trim square.cnf square.lrat

The formula has 2,736 variables and 20,628 clauses. Its SHA-256 with LF line endings is `a57e0673dedaf66b56fc218c4c34a6eebf197ab2b31cf92aed07454bcc6117fb`. The binary proof in our run was 363,632,186 bytes with SHA-256 `8e81f280666139011793cd05b4ec98aa47c9ce18235fbeebd30c7314d74a9ab8`. The generator allows local reproduction without storing this large proof in the repository.
