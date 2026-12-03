import Init

namespace Mod330.SuffixScan

/-- Inspect a candidate together with every candidate following it. -/
def scan (visit : α → List α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => visit x xs + scan visit xs

theorem scan_ge_split (visit : α → List α → Nat) (pre : List α) (x : α) (post : List α) :
    visit x post ≤ scan visit (pre ++ x :: post) := by
  induction pre with
  | nil => exact Nat.le_add_right _ _
  | cons y ys ih =>
    exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- A typed transition computes both the new search state and the remaining
candidate suffix. The enclosing scan and the remaining depth decrease on
separate structural arguments. -/
def count (step : σ → α → List α → σ × List α) : Nat → σ → List α → Nat
  | 0, _, _ => 1
  | k+1, s, xs =>
    scan (fun x tail =>
      let (s', ys) := step s x tail
      if k ≤ ys.length then count step k s' ys else 0) xs

/-- One path that survives the typed transition and the suffix-size cut. -/
inductive Witness (step : σ → α → List α → σ × List α) : Nat → σ → List α → Prop
  | leaf (s : σ) (xs : List α) : Witness step 0 s xs
  | branch {k : Nat} {s t : σ} {pre post ys : List α} {x : α}
      (transition : step s x post = (t, ys)) (enough : k ≤ ys.length)
      (rest : Witness step k t ys) : Witness step (k+1) s (pre ++ x :: post)

theorem positive_of_witness {step : σ → α → List α → σ × List α} {k s xs}
    (h : Witness step k s xs) : 0 < count step k s xs := by
  induction h with
  | leaf => exact Nat.zero_lt_succ 0
  | @branch k s t pre post ys x transition enough rest ih =>
    simp only [count]
    apply Nat.lt_of_lt_of_le _ (scan_ge_split _ pre x post)
    simpa only [transition, if_pos enough] using ih

theorem no_witness_of_zero {step : σ → α → List α → σ × List α} {k s xs}
    (h : count step k s xs = 0) : ¬Witness step k s xs := by
  intro hw
  exact Nat.ne_of_gt (positive_of_witness hw) h

#print axioms no_witness_of_zero

end Mod330.SuffixScan
