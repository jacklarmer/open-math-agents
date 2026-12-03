import Fast

namespace Mod330.Fast

private theorem bit_le_log {m x : ℕ} (hm : m ≠ 0) (hx : m.testBit x = true) :
    x ≤ m.log2 := by
  apply (Nat.le_log2 hm).mpr
  exact le_of_not_gt (fun h => by simp [Nat.testBit_lt_two_pow h] at hx)

theorem mem_members {m x k : ℕ} (hmk : m < 2^k) (hbit : m.testBit x = true) :
    x ∈ members k m := by
  induction k generalizing m with
  | zero => have : m = 0 := by simpa using hmk
            simp [this] at hbit
  | succ k ih =>
    have hm : m ≠ 0 := fun e => by simp [e] at hbit
    have hhi := (Nat.log2_lt hm).mpr hmk
    have hx := bit_le_log hm hbit
    rw [members, if_neg hm, List.mem_cons]
    rcases lt_or_eq_of_le hx with hl | he
    · right
      apply ih
      · have hmod : m % 2^m.log2 < 2^m.log2 := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hpow : (2:ℕ)^m.log2 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        exact hmod.trans_le hpow
      · simpa [Nat.testBit_mod_two_pow, hl] using hbit
    · exact Or.inl he

theorem enough_of_card {m n : ℕ} (T : Finset ℕ) (hsize : n ≤ T.card)
    (hs : ∀ x ∈ T, m.testBit x = true) : enough n m = true := by
  induction n generalizing m T with
  | zero => rfl
  | succ n ih =>
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    have hm : m ≠ 0 := fun e => by simpa [e] using hs t ht
    have sz : n ≤ (T.erase m.log2).card := by
      have := Finset.pred_card_le_card_erase (a := m.log2) (s := T)
      omega
    rw [enough, Bool.and_eq_true]
    refine ⟨by simpa using hm, ih (T.erase m.log2) sz ?_⟩
    intro x h
    have hx := hs x (Finset.mem_erase.mp h).2
    have hl := lt_of_le_of_ne (bit_le_log hm hx) (Finset.mem_erase.mp h).1
    simpa [Nat.testBit_mod_two_pow,hl] using hx

end Mod330.Fast
