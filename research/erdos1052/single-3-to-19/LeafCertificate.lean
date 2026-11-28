import SmallTable

namespace E1052Leaf
open Finset

theorem cap_ge_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ cap q := by
  have h : (2:ℚ) ≤ q := by exact_mod_cast hq
  unfold cap
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

theorem cap_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) : cap q ≤ cap p := by
  have a : (2:ℚ) ≤ p := by exact_mod_cast hp
  have b : (p:ℚ) ≤ q := by exact_mod_cast hpq
  unfold cap
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem chain_step {p q : ℕ} (hq : 2 ≤ q) (h : 2*q ≤ p+1) : factor q * cap p ≤ cap q := by
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have b : 2*(q:ℚ) ≤ p+1 := by exact_mod_cast h
  unfold factor cap
  rw [← mul_div_mul_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith only [mul_nonneg (show 0 ≤ (q:ℚ)+1 by linarith) (sub_nonneg.mpr b)]

/-- The product envelope for all possible large Mersenne leaves.
Taking every exponent from 13 upwards costs at most 2048/2047. -/
def reservoir (j : ℕ) : ℚ := (2:ℚ)^j / (2^j-4)

theorem mersenne_step (j : ℕ) (hj : 13 ≤ j) :
    cap (2^j-1) * reservoir (j+1) ≤ reservoir j := by
  have hN : 8192 ≤ 2^j := le_trans (by decide : 8192 ≤ 2^13)
    (Nat.pow_le_pow_right (by decide) hj)
  have h : (8192:ℚ) ≤ 2^j := by exact_mod_cast hN
  unfold cap reservoir
  rw [Nat.cast_sub (by omega : 1 ≤ 2^j)]
  push_cast
  rw [pow_succ]
  generalize (2:ℚ)^j = v at *
  rw [← mul_div_mul_comm]
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
  nlinarith only [h]

theorem reservoir_ge_one (j : ℕ) (hj : 13 ≤ j) : 1 ≤ reservoir j := by
  have hh : (8192:ℚ) ≤ 2^j := by exact_mod_cast (show 8192 ≤ 2^j from
    le_trans (by decide : 8192 ≤ 2^13) (Nat.pow_le_pow_right (by decide) hj))
  unfold reservoir
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

theorem consecutive_mersenne (a len : ℕ) (ha : 13 ≤ a) :
    (∏ j ∈ range len, cap (2^(a+j)-1)) * reservoir (a+len) ≤ reservoir a := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [prod_range_succ, Nat.add_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (mersenne_step (a+len) (by omega)) ?_) ih
    apply prod_nonneg
    intro j _
    apply le_trans zero_le_one (cap_ge_one ?_)
    have : 2^2 ≤ 2^(a+j) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem mersenne_tail (T : Finset ℕ) (hT : ∀ j ∈ T, 13 ≤ j) :
    (∏ j ∈ T, cap (2^j-1)) ≤ (2048/2047:ℚ) := by
  let len := T.sup id + 1
  have hs : T ⊆ (range len).image (13 + ·) := by
    intro j hj
    refine mem_image.mpr ⟨j-13, mem_range.mpr ?_, by have := hT j hj; omega⟩
    have hj' : j ≤ T.sup id := le_sup (f := id) hj
    dsimp [len]
    omega
  calc
    _ ≤ ∏ j ∈ (range len).image (13+·), cap (2^j-1) := by
      apply prod_le_prod_of_subset_of_one_le hs
      · intro j hj
        apply le_trans zero_le_one (cap_ge_one ?_)
        have : 2^2 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by have := hT j hj; omega)
        omega
      intro j hj _
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      apply cap_ge_one
      have : 2^2 ≤ 2^(13+i) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    _ = ∏ j ∈ range len, cap (2^(13+j)-1) := prod_image (by intro x _ y _ h; exact Nat.add_left_cancel h)
    _ ≤ (∏ j ∈ range len, cap (2^(13+j)-1)) * reservoir (13+len) := by
      apply le_mul_of_one_le_right _ (reservoir_ge_one _ (by omega))
      apply prod_nonneg
      intro j _
      apply le_trans zero_le_one (cap_ge_one ?_)
      have : 2^2 ≤ 2^(13+j) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    _ ≤ reservoir 13 := consecutive_mersenne 13 len (by decide)
    _ = _ := by decide +kernel

end E1052Leaf
