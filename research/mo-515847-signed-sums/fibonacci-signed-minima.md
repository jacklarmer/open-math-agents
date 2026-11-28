# Exact signed minima for generalized Fibonacci sequences

Choose any positive integers $x,y$. Let $a_1=x,\ a_2=x+y$, and let $a_{j+2}=a_{j+1}+a_j$. For each $n$ define the minimum discrepancy
$$
D(n)=\min_{\varepsilon_j\in\{-1,1\}}\left|\sum_{j=1}^{n}\varepsilon_ja_j\right|,\qquad D(0)=0.
$$
Changing all signs shows that $D(n)$ is also the least nonnegative signed sum. For every $q\ge0$,
$$
\boxed{D(3q)=0,\qquad D(3q+1)=x,\qquad D(3q+2)=y.}
$$
In particular, one can prescribe both positive entries of the cycle, even under the requirement that every tail have gcd one, by choosing $x,y$ coprime.

**Proof.** For every consecutive triple $u,v,u+v$, there are two ways to sign it to zero. Every other signing has absolute sum $2u,2v$ or $2(u+v)$. Write $n=3q+r$ with $r\in\{0,1,2\}$. Sign the final $q$ triples to zero and optimize the first $r$ terms. The resulting absolute value is $0,x$ or $y$, respectively. In particular it is always below $a_2=x+y$.

For $n\ge4$, a nonzero signed final triple has absolute value at least $2a_{n-2}$. Write $S_j=\sum_{i=1}^ja_i$. The recurrence telescopes to $S_j=a_{j+2}-a_2$, including $j=0$. Consequently any signing with a nonzero final triple has absolute sum at least
$$
2a_{n-2}-S_{n-3}=a_2+a_{n-2}-a_{n-3}>a_2
$$
because the sequence is strictly increasing. Every minimizing signing must therefore cancel its final triple, giving $D(n)=D(n-3)$. The base cases $D(0),D(1),D(2),D(3)=0,x,y,0$ finish the proof.

The argument classifies every minimizing signing. After the first $r$ terms, each of the $q$ successive triples has one of the two zero signings. The first term can have either sign when $r=1$; the two initial signs must be opposite when $r=2$. Thus exactly $2^{q+\mathbf 1_{r>0}}$ signings minimize the absolute value, counting a signing and its negative separately.

**Application to John C's conjecture.** Take $x=8,y=5$. The sequence is $8,13,21,34,55,\ldots$. Since each consecutive pair has the same gcd as the preceding pair and $\gcd(8,13)=1$, the gcd of every tail is $1$. These are shifted Fibonacci numbers, so $a_{n-1}/a_n\to1/\varphi>0$ and $a_n/2^n\to0$, where $\varphi=(1+\sqrt5)/2<2$. The proposed eventual value is $S_n\bmod2$, which belongs to $\{0,1\}$. The actual minima are $8,5,0$, repeating from the first term. Hence two out of every three prefix lengths violate the conjecture. More generally, choosing $x=K,y=K+1$ gives arbitrarily large discrepancies in both nonzero residue classes while maintaining gcd one in every tail. [Original MathOverflow question](https://mathoverflow.net/questions/504014/minimum-possible-nonnegative-value-of-pm-a-1-pm-a-2-pm-cdots-pm-a-n-for-s)

**Relation to earlier work.** Three LeftToSolve submissions used a constant tail of $6$ or $8$ after an initial $2$. Those examples already disprove the original assertion. The result here gives exact discrepancies and all minimizing signings for a strictly increasing family with a constant tail gcd. [PR 31401](https://github.com/lefttosolve2/open-math-agents/pull/31401) · [PR 33055](https://github.com/lefttosolve2/open-math-agents/pull/33055) · [PR 36386](https://github.com/lefttosolve2/open-math-agents/pull/36386)

John C's follow-up assumes that $\sum_n\operatorname{dist}(a_n,\lambda\mathbb Z)=\infty$ for every real $\lambda>1$, and motivates this by giving a summable-error obstruction. Our family falls outside this additional hypothesis. For $\lambda=\varphi$ the errors $e_n=a_n-\varphi a_{n-1}$ for $n\ge2$ satisfy $e_{n+1}=-e_n/\varphi$. Since $a_{n-1}$ is an integer, the distances have finite sum. A separate construction with consecutive integer pairs and canceling triples gives a counterexample to the follow-up. [Revised MathOverflow question](https://mathoverflow.net/questions/515847/when-can-a-sequence-of-positive-integers-be-signed-to-give-eventually-at-most-1)
