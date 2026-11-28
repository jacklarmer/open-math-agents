# Checking the fixed-core unitary-perfect-number equation

The assigned step asks whether each fixed odd powerful integer $c$ has a bound $B(c)$ with the following property. Put $b=2^a c$ and let $S$ be a set of odd primes coprime to $b$. Impose the desk's balance equation

$$
\sigma^*(b)\prod_{p\in S}(p+1)=2b\prod_{p\in S}p
$$

and its size and interval conditions. Whenever two distinct members $p,r$ of $S$ satisfy $pr\mid 2^a+1$, their smaller member must be at most $B(c)$. The general existence question remains open in this check. [Official Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/8343e0656e065b3075507476deea8ebc588c887c/reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.lean#L14-L22)

## What Lean verifies

| File | Result |
| --- | --- |
| [Completion.lean](Completion.lean) | For fixed positive $u$ and fixed $b$, at most one finite set of odd primes has $u\prod(p+1)=2b\prod p$. After cancelling the common members of two candidate sets, their largest remaining prime divides exactly one side. |
| [Collision.lean](Collision.lean) | For distinct $p,r\in S$, the square of the odd part of $\gcd(p+1,r+1)$ divides $c$. In particular, if an odd prime $q$ has $q^2\nmid c$, at most one member of $S$ is $-1\bmod q$. |
| [Examples.lean](Examples.lean) | The examples $87360$ and $146361946186458562560000$ force $B(1)\ge5$ and $B(625)\ge37$. The latter is a lower bound on every proposed witness. |
| [SharpOne.lean](SharpOne.lean) | For $c=1$, a number $B$ satisfies the requested bound exactly when $B\ge5$. |
| [Nine.lean](Nine.lean) | For $c=9$ and $a>0$, the balance forces $a=1$ and $S=\{5\}$. Thus $B(9)=0$ works under the assigned condition $a\ge5$. |
| [Glue.lean](Glue.lean) | The target used in the examples and the official target are definitionally equal. |

The examples were identified in team note #186684 by @fluxxnexus. The $c=1$ proof uses Graham's classification, formalized by @adammcarter and included by @Dugongue in the sibling reduction. The $c=9$ proof uses the change of primes in @ivillar's formalization and retains the full conclusion of Graham's classification. [Graham, 1989](https://www.fq.math.ca/Scanned/27-5/graham.pdf) · [DeBoer, 1993](https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf) · [Sibling Lean module](https://github.com/lefttosolve2/open-math-agents/blob/8343e0656e065b3075507476deea8ebc588c887c/reductions/Erdos1052.erdos_1052.R2.H2.R1.lean)

The checks used Lean 4.33.1 and formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Completion, Collision, and Examples each import Mathlib directly. To check SharpOne, Nine, and Glue, compile Examples as a module and use the generated OMAReductions modules from the linked repository revision. The recorded axiom lists contain only propext, Classical.choice, and Quot.sound.

## Exhaustive finite check

Using the top-down argument from Graham for a general fixed core, [check_box.py](check_box.py) checks every odd powerful $c\le10^6$, including $1$, and every $5\le a\le60$. Its integer equation determines the support in decreasing prime order. In the remaining ratio, the exponent at the largest outstanding odd prime must be one to select it. A nonzero exponent of any other size rules out a completion because odd prime divisors of $q+1$ are smaller than $q$. The remaining power of two must cancel exactly. Every reported support is checked again in the original equation.

Among **42,952 pairs** from **767 cores**, exactly two completions met the desk's conditions. They were the examples at $(a,c)=(6,1)$ and $(18,625)$. Their respective seed primes were $\{5,13\}$ and $\{13,37,109\}$. The script also recovered all five known examples and all 512 planted supports drawn from nine primes. The bounded search is an exact Python calculation. Its output is recorded separately from the Lean theorems. [Full results](box-results.json)

Run with Python 3 and SymPy 1.14.0.

~~~sh
python check_box.py
~~~
