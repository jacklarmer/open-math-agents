import OMAStatements.S_oeis_a390112
import Mathlib

open OMA.S_oeis_a390112

private lemma zero_blocks (q d : ℕ) :
    (alternating (List.replicate q 0 ++ [d])).natAbs = d := by
  induction q with
  | zero => simp [alternating]
  | succ q ih => simpa [List.replicate_succ, alternating] using ih

private lemma small_block (e : ℕ) : blockSum (10 ^ e) ≤ 100 := by
  have hr : e % 3 < 3 := Nat.mod_lt _ (by decide)
  have hd : 10 ^ (e % 3) ≤ 100 := by
    interval_cases h : e % 3 <;> decide
  have split : 10 ^ e = 1000 ^ (e / 3) * 10 ^ (e % 3) := by
    calc
      10 ^ e = 10 ^ (3 * (e / 3) + e % 3) := by congr 1; omega
      _ = 1000 ^ (e / 3) * 10 ^ (e % 3) := by rw [pow_add, pow_mul]; norm_num
  unfold blockSum
  rw [split, Nat.digits_base_pow_mul (by decide) (by positivity),
    Nat.digits_of_lt 1000 _ (by positivity) (by omega), zero_blocks]
  exact hd

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a390112.main) := by
  intro hall
  have hnot : ∀ k : ℕ, 0 < k → 10000 ≠ 1000 ^ k := by
    intro k hk
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with h | h
    · subst k
      decide
    · have hlarge : (1000 : ℕ) ^ 2 ≤ 1000 ^ k :=
        Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hlarge
      omega
  obtain ⟨b, _, hb⟩ := hall 10000 hnot
  have hs := small_block (4 * b)
  rw [pow_mul] at hs
  change blockSum (10000 ^ b) ≤ 100 at hs
  omega
