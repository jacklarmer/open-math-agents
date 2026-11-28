import Mathlib

/-!
# A398259 and the zero positions A398307

Source: Bence Bernáth, https://oeis.org/A398259 and https://oeis.org/A398307.
The hypotheses proposed in A398259 are that the 26 zero positions through one
million are all the zero positions, and that the term divided by its index
tends to one. The first term has index one.
-/

namespace OMA.S_oeis_a398259

def digitSum (v : ℕ) : ℕ := (Nat.digits 10 v).sum

/-- The current term and the last index strictly before it of each earlier value. -/
structure RecState where
  value : ℕ
  last : Std.TreeMap ℕ ℕ

/-- At index i use the previous occurrence of the digit sum, if any, before
recording the current value at i. A stored zero denotes a missing index. -/
def advance (i : ℕ) (s : RecState) : RecState :=
  let j := s.last.getD (digitSum s.value) 0
  ⟨if j = 0 then 0 else i - j, s.last.insert s.value i⟩

/-- The step at index zero records the sentinel zero, so index one starts
with value zero and no positive previous occurrence. -/
def state : ℕ → RecState
  | 0 => ⟨0, ∅⟩
  | i + 1 => advance i (state i)

def a (n : ℕ) : ℕ := (state n).value

def zeroPositions : Finset ℕ :=
  {1, 2, 4, 6, 11, 13, 18, 21, 25, 33, 46, 170, 187, 196, 288, 320, 334,
   424, 433, 437, 455, 505, 514, 523, 530, 541}

theorem main : (∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n ∈ zeroPositions)) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a398259
