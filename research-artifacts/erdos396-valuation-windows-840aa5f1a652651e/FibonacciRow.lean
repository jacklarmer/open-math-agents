import Mathlib

/-! Finite binary supports satisfying a shifted Schreier condition. The empty
support is included. For a wrapped valuation row the positive integer `q`
corresponds to a nonempty support, and `H = C - 1`. -/

namespace Erdos396.WindowCount

open Finset

def supports (L H : ℕ) : Finset (Finset ℕ) :=
  (range L).powerset.filter fun S => ∀ i ∈ S, S.card ≤ i + H

theorem supports_card (L H : ℕ) :
    (supports L H).card = ∑ w ∈ range (L + H + 1), (L - (w - H)).choose w := by
  classical
  let row := fun w => (Ico (w-H) L).powersetCard w
  have eqset : supports L H = (range (L+H+1)).biUnion row := by
    ext S
    simp only [supports, mem_filter, mem_powerset, mem_biUnion, mem_range, row, mem_powersetCard]
    constructor
    · rintro ⟨hs,hd⟩
      have hsL : S.card ≤ L := by simpa using card_le_card hs
      refine ⟨S.card, by omega, ?_,rfl⟩
      intro i hi
      have hiL := mem_range.mp (hs hi)
      have hdi := hd i hi
      exact mem_Ico.mpr ⟨by omega,hiL⟩
    · rintro ⟨w,_,hs,hsize⟩
      constructor
      · intro i hi
        exact mem_range.mpr (mem_Ico.mp (hs hi)).2
      · intro i hi
        have hlow := (mem_Ico.mp (hs hi)).1
        omega
  rw [eqset, card_biUnion]
  · simp [row, Nat.card_Ico]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro s hsi hsj
    exact hij ((mem_powersetCard.mp hsi).2.symm.trans (mem_powersetCard.mp hsj).2)

theorem supports_fibonacci (L H : ℕ) :
    (supports L H).card + (∑ w ∈ range (H+1), ((L+H-w).choose w - L.choose w)) =
      Nat.fib (L+H+1) := by
  classical
  rw [supports_card, Nat.fib_succ_eq_sum_choose]
  have swap := @Finset.Nat.sum_antidiagonal_swap ℕ _ (L+H) (fun p => p.1.choose p.2)
  rw [← swap]
  change _ = ∑ p ∈ antidiagonal (L+H), p.2.choose p.1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => b.choose a)]
  let adj := fun w => if w ≤ H then (L+H-w).choose w - L.choose w else 0
  have extend : ∑ w ∈ range (H+1), ((L+H-w).choose w - L.choose w) =
        ∑ w ∈ range (L+H+1), adj w := by
    calc
      _ = ∑ w ∈ range (H+1), adj w := by
        refine sum_congr rfl fun w hw => ?_
        have hs := mem_range.mp hw
        simp [adj, show w ≤ H by omega]
      _ = _ := by
        apply sum_subset (range_mono (by omega))
        intro i _ hi
        have large : H < i := by simp at hi; omega
        simp [adj, Nat.not_le_of_gt large]
  rw [extend, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases small : w ≤ H
  · have hmono := Nat.choose_le_choose w (show L ≤ L+H-w by omega)
    simp only [adj, if_pos small, Nat.sub_eq_zero_of_le small, Nat.sub_zero]
    omega
  · have index : L - (w-H) = L+H-w := by omega
    simp [adj,small,index]

#print axioms supports_card
#print axioms supports_fibonacci

end Erdos396.WindowCount
