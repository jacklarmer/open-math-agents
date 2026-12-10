import Mathlib

/-!
The gap `2*k + 2 - r` was used in the reduction in PR 230757. The
two integer weights below encode all skipped positions along the actual
orbit. Their balance equation is both necessary and sufficient for a hit.
-/

namespace Erdos261OrbitBalance

def step (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2)

def gap (p : ℕ × ℕ) : ℤ := 2 * (p.1 : ℤ) + 2 - (p.2 : ℤ)

def skip (p : ℕ × ℕ) : ℤ := if p.1 + 1 < p.2 then 0 else 1

theorem gap_step (p : ℕ × ℕ) :
    gap (step p) = 2 * gap p - 2 * skip p * (p.1 : ℤ) := by
  rcases p with ⟨k,r⟩
  by_cases h : k + 1 < r
  · simp [gap, step, skip, h, Nat.cast_sub (show k ≤ r by omega)]
    ring
  · simp [gap, step, skip, h]
    ring

theorem coordinate (p : ℕ × ℕ) (t : ℕ) : (step^[t] p).1 = p.1 + t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', step, ih]; omega

/-- If position `t` is skipped, its weights enter as `2` and `2*t`.
Every subsequent step doubles both weights. -/
def weights (p : ℕ × ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | t + 1 =>
    let w := weights p t
    let s := skip (step^[t] p)
    (2*w.1 + 2*s, 2*w.2 + 2*s*(t : ℤ))

/-- Each skipped index i contributes 2^(t-i), and its index-weighted
contribution is i*2^(t-i). -/
theorem weights_eq_sums (p : ℕ × ℕ) (t : ℕ) :
    weights p t =
      (∑ i ∈ Finset.range t, 2^(t-i) * skip (step^[i] p),
       ∑ i ∈ Finset.range t, 2^(t-i) * skip (step^[i] p) * (i : ℤ)) := by
  induction t with
  | zero => simp [weights]
  | succ t ih =>
    simp only [weights, ih, Finset.sum_range_succ, show t+1-t=1 by omega,
      pow_one, Finset.mul_sum]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [show t+1-i = t-i+1 by have := Finset.mem_range.mp hi; omega, pow_succ]
      ring
    · congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [show t+1-i = t-i+1 by have := Finset.mem_range.mp hi; omega, pow_succ]
      ring

theorem balance (p : ℕ × ℕ) (t : ℕ) :
    gap (step^[t] p) + (weights p t).1*(p.1 : ℤ) + (weights p t).2 = 2^t * gap p := by
  induction t with
  | zero => simp [weights]
  | succ t ih =>
    rw [Function.iterate_succ_apply', gap_step, coordinate, Nat.cast_add, pow_succ]
    simp only [weights]
    linear_combination 2 * ih

theorem hit_iff (n t : ℕ) :
    let p := (n+1,2*n)
    (step^[t] p).2 = n + 1 + t ↔
      4 * (2 : ℤ)^t = (1+(weights p t).1)*((n : ℤ)+1) + (weights p t).2 + t + 2 := by
  let p := (n+1,2*n)
  change (step^[t] p).2 = n+1+t ↔ _
  have h := balance p t
  have hfirst := coordinate p t
  have h0 : gap p = 4 := by simp [p, gap]; ring
  rw [h0] at h
  unfold gap at h
  rw [hfirst] at h
  change 2 * ((n+1+t : ℕ) : ℤ) + 2 - ((step^[t] p).2 : ℤ) +
    (weights p t).1*((n+1 : ℕ) : ℤ) + (weights p t).2 = 2^t * 4 at h
  push_cast at h
  change (step^[t] p).2 = n+1+t ↔
    4 * (2 : ℤ)^t = (1+(weights p t).1)*((n : ℤ)+1) + (weights p t).2 + t + 2
  rw [← Nat.cast_inj (R := ℤ)]
  push_cast
  constructor <;> intro hh <;> linarith only [h, hh]

end Erdos261OrbitBalance

#print axioms Erdos261OrbitBalance.gap_step
#print axioms Erdos261OrbitBalance.coordinate
#print axioms Erdos261OrbitBalance.weights_eq_sums
#print axioms Erdos261OrbitBalance.balance
#print axioms Erdos261OrbitBalance.hit_iff
