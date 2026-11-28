# Sparse repeated primes in Erdős problem 1052

Let $n$ be unitary perfect, $a=v_2(n)$, and $S$ the odd primes whose
squares divide $n$. Under the admissibility conditions of the linked
reduction, $a\equiv16\pmod{32}$ implies $65537^{16}\mid n$.
The question of a uniform upper bound for $a$ in the residue family remains open.
[Official residue statement and admissibility conditions](https://github.com/lefttosolve2/open-math-agents/blob/8343e0656e065b3075507476deea8ebc588c887c/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean)

| File | Verified result |
| --- | --- |
| `Addable.lean` | An exact threshold for adjoining one prime to a fixed set and the resulting upper bound on an outside prime of residue two modulo three with odd exponent, when the enlarged product has a positive margin. |
| `ForcedWitness.lean` | If $3,5\mid n$, $4\mid a$, and every member of $S$ is at least 128, every superset of $S$ consisting of primes greater than five satisfies the required residue conclusion. |
| `FermatWitness.lean` | With $2\mid n$, $9\nmid n$, $v_5(n)=1$, and $a>0$ divisible by four, a repeated prime of residue two modulo three divides the Fermat number of index $v_2(a)$. The file also proves the exponent restriction at 65537 used in the last step. |
| `FiveChain.lean` | The theorem `E1052Residue.sparse_fermat_four_power` gives the divisibility by $65537^{16}$ stated above. The file also proves that a finite family with a common allowed set of repeated odd primes has at most as many distinct Fermat indices as that set has primes, under the divisibility conditions in `family_index_card`. The sixteenth-power result uses the existing bound in the case without a five-chain. [Existing Lean reduction](https://github.com/lefttosolve2/open-math-agents/blob/8343e0656e065b3075507476deea8ebc588c887c/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.lean) |
| `ExtraExponents.lean` | For an admissible set $S$ and $a ≥ 10$, if $32$ divides the exponent of $65537$ in $n$, then $128$ divides that exponent. |
| `ResidueAudit.lean` | Prints the axioms of the main declarations using Lean's `#print axioms`. |

## Replay

The check uses Lean 4.33.1, formal-conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, open-math-agents at
`8343e0656e065b3075507476deea8ebc588c887c`, and the formal-conjectures
manifest's mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
Install Git, Python 3 and elan. Extract this archive into a directory named
`residue`. From its parent, run the following in a shell with `python`, `git`,
and `lake` available.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git clone https://github.com/lefttosolve2/open-math-agents.git open-math-agents
git -C open-math-agents checkout --detach 8343e0656e065b3075507476deea8ebc588c887c
cd formal-conjectures
lake exe cache get
lake build FormalConjecturesUtil
lake env python ../residue/replay.py ../open-math-agents
```

The replay script reads `FormalConjectures/ErdosProblems/1052.lean` and the
three `reductions/Erdos1052.erdos_1052.*.lean` ancestors from the pinned Git
objects. It stages the ancestors under their `OMAReductions` import names and
compiles them before the five included proofs and axiom audit. The conjecture
statement in the upstream file contains a placeholder. The listed derived
theorems use only Lean's foundational axioms `propext`, `Classical.choice`,
and `Quot.sound`, or a subset of them.
