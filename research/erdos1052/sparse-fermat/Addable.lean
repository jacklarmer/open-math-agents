import Mathlib

/-! # The exact cutoff for enlarging an admissible set by one prime -/

namespace E1052Residue

/-- The contribution of the old primes, evaluated with the denominator for one extra prime. -/
def enlargedProduct (S : Finset ℕ) : ℚ :=
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - ((S.card : ℚ) + 1)))

private abbrev T : ℚ := 2101 / 2097

/-- Multiplication by the positive new denominator makes insertion admissibility a linear
inequality in the proposed new prime. -/
theorem insert_product_iff {S : Finset ℕ} {q : ℕ} (hq : q ∉ S) (hqsize : S.card + 4 ≤ q) :
    (∏ z ∈ insert q S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - ((insert q S).card : ℚ)))) ≤ T ↔
      enlargedProduct S + T * ((S.card : ℚ) + 3) ≤ (T - enlargedProduct S) * q := by
  rw [Finset.card_insert_of_notMem hq, Nat.cast_add, Nat.cast_one, Finset.prod_insert hq]
  change ((q : ℚ) + 1) / ((q : ℚ) - 2 - ((S.card : ℚ) + 1)) * enlargedProduct S ≤ T ↔ _
  have hqsize' : (S.card : ℚ) + 4 ≤ q := by exact_mod_cast hqsize
  have hpos : (0 : ℚ) < (q : ℚ) - 2 - ((S.card : ℚ) + 1) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith only [h]

/-- At zero or negative margin the old primes already consume the budget, before the
strictly positive cost of the inserted prime is included. -/
theorem no_insert_at_full_budget {S : Finset ℕ} {q : ℕ} (hq : q ∉ S)
    (hqsize : S.card + 4 ≤ q) (hfull : T ≤ enlargedProduct S) :
    ¬ (∏ z ∈ insert q S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - ((insert q S).card : ℚ)))) ≤ T := by
  rw [insert_product_iff hq hqsize]
  have hnonpos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfull) (Nat.cast_nonneg (α := ℚ) q)
  have hT : 0 < T := by norm_num [T]
  have hs : 0 ≤ (S.card : ℚ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hT.le hs]

/-- In the positive-margin case this is the precise rational threshold, with no rounding. -/
def insertCutoff (S : Finset ℕ) : ℚ :=
  (enlargedProduct S + T * ((S.card : ℚ) + 3)) / (T - enlargedProduct S)

theorem insert_product_iff_cutoff {S : Finset ℕ} {q : ℕ} (hq : q ∉ S)
    (hqsize : S.card + 4 ≤ q) (hmargin : enlargedProduct S < T) :
    (∏ z ∈ insert q S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - ((insert q S).card : ℚ)))) ≤ T ↔
      insertCutoff S ≤ q := by
  rw [insert_product_iff hq hqsize, insertCutoff, div_le_iff₀ (sub_pos.mpr hmargin), mul_comm (q : ℚ)]

/-- The universal residue condition bounds every outside prime of residue two and odd exponent
by the same explicit cutoff, provided the old primes have room at the enlarged cardinality. -/
theorem odd_factor_lt_cutoff {S : Finset ℕ} {n q : ℕ}
    (hS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 4 ≤ z)
    (hmargin : enlargedProduct S < T)
    (H : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      (∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)))) ≤ T →
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (hq : q.Prime) (hqn : q ∉ S) (h128 : 128 ≤ q) (hsize : S.card + 4 ≤ q)
    (hmod : q % 3 = 2) (hodd : Odd (n.factorization q)) :
    (q : ℚ) < insertCutoff S := by
  by_contra! hcut
  have hadm : ∀ z ∈ insert q S, z.Prime ∧ 128 ≤ z ∧ (insert q S).card + 3 ≤ z := by
    rw [Finset.card_insert_of_notMem hqn]
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨hq, h128, by omega⟩
    · obtain ⟨hzp, hb, hc⟩ := hS z hz
      exact ⟨hzp, hb, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (H (insert q S) (Finset.subset_insert _ _)
    hadm ((insert_product_iff_cutoff hqn hsize hmargin).mpr hcut) q (Finset.mem_insert_self _ _) hmod)

end E1052Residue
