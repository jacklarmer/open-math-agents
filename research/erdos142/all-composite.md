# Exact diagonal mixed van der Waerden numbers for all sufficiently large composite lengths

For a length $k$, let $r_k(N)$ be the largest size of a subset of $[1,N]$ containing no positive-step $k$-term arithmetic progression. Write $f(N,k)=N-r_k(N)$ for the least number of points meeting every such progression. The mixed number $w_2(k;r)$ is the smallest $N$ for which $f(N,k)\ge r$: a colouring avoiding a long progression in the designated colour can use at most one point in each of the other $r-1$ colours.

**Theorem 1.** For every sufficiently large composite $k$, if $p$ is its largest preceding prime, then

$$
w_2(k;k)=(k-1)p+3.
$$

Together with the known prime case $w_2(p;p)=p(p-1)+1$, this determines the diagonal mixed number for every sufficiently large integer.

**Theorem 2.** There is an absolute $c>0$ such that, for every sufficiently large prime $p$ and every integer $0\le u\le c p/(\log p)^{12}$,

$$
r_p\bigl(p(p-1)+u\bigr)=(p-1)^2.
$$

In particular, $w_2(p;p+y)=p(p-1)+y+1$ throughout $0\le y$ and $y+1\le c p/(\log p)^{12}$.

**Theorem 3.** For every sufficiently large integer $k$,

$$
f(k^2,k)\ \ge\ k+c\,k/(\log k)^{12}
$$

after decreasing the absolute constant $c$ if necessary.

Maran, Reddy, Sharma and Tripathi proved the lower bound in Theorem 1. Their table gives $w_2(10;10)=69$, whereas the eventual formula gives 66 there. Their Conjecture 4.1 concerns the special gap $k-p=2$. On the Left to Solve board, @hrishikeshio gave the missing-site argument for that case (#185028) and an argument counting many strings of the same step for the prime plateau, through $u\le a\sqrt{p\log p}$ (#187169). @strantalis formalized a private-row overlap estimate (#187708). Here we keep **every** long affine run, including runs of composite step. Coprime strides and adjacent pairs of singleton rows allow different steps to be counted together. The three theorems in this note are mathematical proofs. A previous standalone Lean proof covers Theorem 1 when $(k-p)^5\le k$ beyond an explicit threshold. [MRST, Theorem 2.1, Table 3 and Conjectures 4.1–4.2](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [Left to Solve team board](https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta) · [Verified prime-gap range](https://github.com/jacklarmer/open-math-agents/blob/46e122dd00bd6c39076e583a095d4ca786da9c57/research/erdos142/variable-prime-gap.lean)

## A counting lemma for different steps

Use $k\to\infty$ and a board of length $N\le k^2$ with $N/k^2\to1$. Put $R=\lfloor N/k\rfloor$. Let $H\subseteq[1,N]$ meet every $k$-term progression and put $M=|H|$. The $R$ full rows of length $k$ each need a mark. Let $S=M-R\ge0$. Assume $S\le c k/(\log k)^{12}$, with $c$ a sufficiently small absolute constant. All estimates below are uniform in this range.

At most $S$ rows have several marks. The singleton rows form at most $S+1$ runs. Runs of length less than $L=\lfloor R/[4(S+1)]\rfloor$ cover at most $R/4$ rows, so the other runs cover at least $R/2$ rows for large $k$. Extend the board to $k^2$ by marking every new position and translate to zero-based coordinates. Every $k$-term progression is still hit. Each long original run lies inside a maximal singleton run of the extended square. For small enough $c$, $L$ exceeds $C_0(\log k)^{12}$ in Korsky's Lemma 2.2. Thus the marks along each long run have constant positive step $e$, with

$$
0\le h=k-e\le (k-1)/(L-1)=O(S+1).
$$

In particular $e/k\to1$. Korsky's proof of Theorem 1.1 also uses the fact that disjoint step-$e$ progressions force marks in other residue classes. We will use that count on the different boards below. [Korsky, Lemma 2.2 and Section 3](https://arxiv.org/html/2606.01780v2#S2.L2)

Extend each retained run along its own residue class modulo its own $e$, taking the maximal string of **consecutive marked sites of that class** containing the run. Count identical strings once. For a string write $m$ for its length, $T$ for the total number of sites of its class on the board, and $l=T-m$. We have $m\ge L$, $m\le M$ and $T/k\to1$. An interior site means a class member with both neighbours at distance $e$ on the board.

We claim that the following conditions, imposed on all the retained strings, contradict the existence of $H$.

1. If $h=0$, the string's class has at least one missing site.
2. If $h>0$, the class has a missing interior site, and the number of marks outside that class is at most $C l$ for an absolute $C$.

To prove the claim, choose the end of the string with the larger number $j\ge l/2$ of class sites beyond it, and call the nearest such site $x$. It is missing by maximality. When $h>0$, we have $j\ge2$: if both ends had at most one more class site, every interior site would be marked. In the direction towards the string the farthest string member is $me$ away. In the opposite direction at least $(j-1)e$ positions remain on the board.

Test positive steps $d$ coprime to $e$ with $d\le s$. Take $s=\lfloor m/2\rfloor$ for $h=0$ and otherwise put

$$
s=\min\bigl(\lfloor m/2\rfloor,\lfloor(j-1)e/h\rfloor\bigr).
$$

Orient towards the string and use offsets $-hd,-(h-1)d,\ldots,0,\ldots,(e-1)d$ from $x$. These are $k$ terms. They fit by the distance bounds, and $h<e$. Coprimality makes $x$ their only site in its class. Every hit therefore has another residue and is at a positive distance from $x$ divisible by $d$.

Write $\Lambda_e(s)=\operatorname{lcm}\{d\le s:\gcd(d,e)=1\}$. Each prime dividing $e$ removes at most one maximal prime power from $\operatorname{lcm}(1,\ldots,s)$, of size at most $s$. The elementary binomial bound $2^s/(s+1)\le\operatorname{lcm}(1,\ldots,s)$ follows by noting that every binomial coefficient in row $s$ divides that lcm, for instance by the factorial valuation formula. Consequently

$$
\log\Lambda_e(s)\ge s\log2-\log(s+1)-\omega(e)\log s.
$$

Here $\omega(e)\le\log_2 k$ and $s\gg(\log k)^{12}$ uniformly: $m\ge L$, and when present the second cutoff is at least $\lfloor e/h\rfloor$ with $h=O(S+1)$. Thus $\log\Lambda_e(s)>s/2$ for large $k$. If $b$ marks suffice to hit all the tests, their distances have product at most $N^b$, divisible by $\Lambda_e(s)$.

If the backward cutoff is smaller, $j\ge2$ gives $j-1\ge l/4$, hence $s\ge le/(4h)-1$. Condition 2 bounds all possible hits by $Cl$, whereas $e/h\gg(\log k)^{12}\gg\log N$. The two bounds on $\log\Lambda_e(s)$ contradict one another. Every retained string can therefore test all coprime strides up to $\lfloor m/2\rfloor$.

For each string form an interval $I$ of **row-pair indices**: $i\in I$ when both full rows $i$ and $i+1$ lie wholly inside the span from the string's first to its last mark. Its length is at least $(m-1)e/k-3\gg m$. Each originating run supplies a private index in $I$: choose two consecutive singleton rows away from its two ends. A second string whose span contains both full rows must have a mark in each, since its step is at most the row width. The two marks must be exactly the same two singleton marks. They are consecutive along the second string as well: any intervening site would be another mark in one of those two rows. Thus the step, residue and maximal string are identical. Each retained interval consequently has an index belonging to none of the others. At most two intervals can contain any index, since among three intervals meeting at one index, the two outermost intervals cover the third, or one interval contains another.

In each full row $i\in I$ choose a representative of the string's residue. It cannot hit a test from $x$. Let $E_i$ count surplus marks above one in a full row and all marks in the tail, so $\sum E_i=S$. The tests lie in an interval $J$ containing $I$ and at most $O(1+hm/k)$ further row indices. Indeed the forward part stays within the string's span apart from the row of $x$ and the boundary rows, while the backward part reaches at most $hm/2$ additional positions. Include the tail as an extra row when necessary. Every possible hit is an extra mark from $J$ or a representative from one of the additional full rows. Thus

$$
m\ll\left(1+hm/k+\sum_{i\in J} E_i\right)\log k
\quad\Longrightarrow\quad
m\ll\left(1+\sum_{i\in J}E_i\right)\log k,
$$

because $h\log k/k=o(1)$ uniformly. The representatives may be chosen separately for each string; $E_i$ is independent of these choices.

The enlarged intervals have multiplicity $O(\log k)$. Fix a row $x_0$ and group $I$ by dyadic length $D\le |I|<2D$. Every $I$ for which $x_0\in J$ then lies in a window of $O(D)$ rows about $x_0$, since $m=O(|I|)$ and $h\le k$. Original intervals have multiplicity at most two, so this window accommodates only $O(1)$ such intervals of that size. There are $O(\log k)$ sizes. Summing the preceding estimate over at most $S+1$ strings gives $\sum m=O((S+1)(\log k)^2)=o(k)$. Yet their union contains the marks in at least $R/2$ distinct singleton rows. This proves the claim.

## Composite lengths

Take $N=(k-1)p+3$. Suppose $f(N,k)\le k-1$ and pad the hitting set to $M=k-1$. Then $R=p-1$ and $S=g=k-p$ for all large $k$. Baker, Harman and Pintz give $g\le k^{0.525}$ for all sufficiently large composite $k$, so the counting lemma applies. [Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)

If $e\le p$, every residue has at least $k-1$ sites, and classes $1,2,3$ have at least $k$. Each of those three classes requires a mark by its step-$e$ progression starting at $1,2,3$, respectively. If a class with $T\ge k$ had every interior marked, it would have at least $k-2$ marks plus two in the other active classes. If $T=k-1$, it lies outside these three and would have $k-3$ interior marks plus three others. Both contradict $M=k-1$. The off-class mark count is at most $M-m\le T-m=l$.

If $e>p$, the integer $e\le k$ is composite. Take its least prime factor $q\le\sqrt k$. In each of $\lfloor N/(qk)\rfloor$ disjoint windows of $qk$ sites, the $q$ progressions of step $q$ and length $k$ need a mark in each residue. All string marks lie in a single one of those residues. At least $(q-1)\lfloor N/(qk)\rfloor\ge k/4$ marks therefore lie outside that residue for large $k$, uniformly in $q$: the lower bound is $(1-1/q)N/k-(q-1)$. Thus $m\le3k/4$, $T\sim k$, and $l\gg k$. The class cannot have all its interiors marked, since that would leave fewer than $k/4$ marks outside it. Its off-class count is at most $M=O(l)$. Both cases satisfy the relevant conditions of the counting lemma. This contradiction proves $f(N,k)\ge k$; the matching lower construction of MRST proves Theorem 1.

## The prime plateau

Now put $k=p$ prime and $N=p(p-1)+u$. For $u=0$, the $p-1$ disjoint full rows require $p-1$ marks. The multiples of $p$ suffice because every admissible step is less than $p$. For $1\le u\le c p/(\log p)^{12}$, suppose that $M=p+u-2$ marks suffice. Here $R=p-1$ and $S=u-1$. If $e=p$ and its class were full, that class together with the other step-$p$ progressions starting in $1,\ldots,u$ would require $p+u-1$ marks. This holds whether the class is among those $u$ or outside them.

If $e<p$, the first $pe$ sites fit on the board. Their $e$ progressions of step $e$ and length $p$ require $e-1$ marks outside the chosen class. The entire class thus has at most $M-(e-1)=u+(p-e)-1=O(u+1)=o(p)$ marks, whereas $T\sim p$. There is a missing interior site and $l\gg p$. The counting lemma again gives a contradiction. Therefore $r_p(N)\le N-(p+u-1)=(p-1)^2$. The nonmultiples of $p$ on the initial $p(p-1)$ sites give a set of exactly that size already at $u=0$, proving equality throughout. Evaluating $f$ at $u=y$ and $u=y+1$ gives the stated mixed-number threshold.

## The square

On $N=k^2$ suppose $M=k+\lfloor c k/(\log k)^{12}\rfloor$ marks suffice. Then $R=k$ and $S=M-k$. For every retained step $e\le k$, the first $ke$ sites contain the $e$ disjoint step-$e$ progressions of length $k$. At least $e-1$ marks are outside the chosen residue. Thus the whole class has at most $M-(e-1)=S+(k-e)+1=O(S+1)=o(k)$ marks, though $T\sim k$. Both missing-site conditions follow. The contradiction from the counting lemma proves Theorem 3. Korsky's Theorem 1.1 gives $f(k^2,k)\ge k+k^{1-\varepsilon}$ eventually for each fixed $\varepsilon>0$. His Conjecture 1.3 asks for $(2-o(1))k$ and remains open in this argument. [Korsky, Theorem 1.1 and Conjecture 1.3](https://arxiv.org/html/2606.01780v2#S1)

Korsky's acknowledgements also record an earlier claim of the stronger lower bound $k+\Omega\!\left(k(\log\log k/\log k)^2\right)$ by GPT Astra. That argument is omitted from the preprint. Theorem 3 supplies a separate proof at the exponent shown here. [Korsky, acknowledgements, p. 10](https://arxiv.org/pdf/2606.01780v2#page=10)
