# Squared factorial windows through 500 million

For positive starts $n$ up to 500,000,000, the following counts give the number for which $((n+k)!)^2$ divides $(2n)!$. A start can contribute to several widths.

| Largest start tested | Width 4 | Width 5 | Width 6 | Width 7 | Width 8 | Width 9 or larger |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 50,000,000 | 6,054 | 443 | 25 | 0 | 0 | 0 |
| 500,000,000 | 73,940 | 6,356 | 500 | 31 | 3 | 0 |

The three width-eight starts are 159,329,607, 255,278,304, and 309,039,461. The first agrees with OEIS A343507. The file `witnesses.txt` lists all 6,356 starts of width at least five as `w n k`, with the greatest valid width for that start. Every larger width fails if width nine fails, by factorial divisibility. Whether infinitely many starts work at each fixed width $k\ge4$ remains open. [OEIS A343507](https://oeis.org/A343507) · [Erdős problem 727](https://www.erdosproblems.com/727)

## Verification

The first program factors the successive integers $n+i$ by a least-prime-factor sieve. It counts carries in base $p$ when doubling $n$, which by Kummer gives the exponent of $p$ in the central binomial coefficient. It compares that exponent with twice the accumulated exponent of $p$ in the rising product. Once a width fails, all greater widths fail. A prime greater than the maximum width can occur in only one of these consecutive integers.

The independent program sieves every integer $m$ having a prime divisor $p$ with $p^2>2m$. If a successor $m=n+i$ has such a divisor, the central binomial coefficient has at most one factor of $p$, while the squared window needs at least two. For the remaining candidates the program uses trial division and Legendre's floor sums to compare the exponents of $(2n)!$ and $((n+k)!)^2$ directly. At each new width only divisors of the newly appended integer can produce a failure. The runs agree on all counts at widths four and above and every individual witness at widths five and above. Direct integer factorials independently reproduce all fourteen width totals through $n=1{,}500$.

The checkpoint through one million reproduces @LautaroPetaccio's earlier desk counts. The first-solution comparisons use OEIS A343507. The general central-binomial window formulation also appears in @Katsurado's project notes.

To reproduce the results use Python 3 and GCC or Clang. Run `python replay.py --cc clang` from this directory. The programs run sequentially and each requires about 1 GB of memory for the larger bound.
