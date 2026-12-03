import Mathlib

namespace Mod110.Ordered

/-- Extend a partial set by the least unused residue, leaving only larger residues. -/
theorem exists_next_by_val {A W : Finset (ZMod 110)} (hin : W ⊆ A)
    (hcard : W.card < A.card) :
    ∃ x ∈ A, x ∉ W ∧ insert x W ⊆ A ∧ (insert x W).card = W.card + 1 ∧
      ∀ y ∈ A, y ∉ insert x W → x.val < y.val := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (A \ W) ZMod.val
    (Finset.sdiff_nonempty_of_card_lt_card hcard)
  obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.mp hx
  refine ⟨x, hxA, hxW, Finset.insert_subset hxA hin, Finset.card_insert_of_notMem hxW, ?_⟩
  intro y hy hyout
  have hnot : y ∉ W := fun h => hyout (Finset.mem_insert_of_mem h)
  have hne : x.val ≠ y.val := fun h =>
    hyout ((ZMod.val_injective 110 h) ▸ Finset.mem_insert_self x W)
  exact lt_of_le_of_ne (hmin y (Finset.mem_sdiff.mpr ⟨hy, hnot⟩)) hne

/-- The four residues outside the prescribed seeds have strictly increasing natural
representatives in the range from 2 through 109. -/
theorem exists_tail_four {B : Finset (ZMod 110)} (hcard : B.card = 6)
    (h0 : 0 ∈ B) (h1 : 1 ∈ B) :
    ∃ a b c d : ℕ, 2 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < 110 ∧
      B = {0, 1, (a : ZMod 110), (b : ZMod 110), (c : ZMod 110), (d : ZMod 110)} := by
  classical
  let T := (B.erase 0).erase 1
  let N := T.image ZMod.val
  have h1' : (1 : ZMod 110) ∈ B.erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, h1⟩
  have hN : N.card = 4 := by
    rw [show N.card = T.card from Finset.card_image_of_injective _ (ZMod.val_injective 110)]
    dsimp only [T]
    rw [Finset.card_erase_of_mem h1', Finset.card_erase_of_mem h0, hcard]
  let f := N.orderEmbOfFin hN
  have member (i : Fin 4) : (f i : ZMod 110) ∈ T ∧ f i < 110 := by
    have hi : f i ∈ N := Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨w, hw, hwval⟩ := Finset.mem_image.mp hi
    rw [← hwval, ZMod.natCast_zmod_val]
    exact ⟨hw, w.val_lt⟩
  have bounds (i : Fin 4) : 2 ≤ f i := by
    obtain ⟨ht, _⟩ := member i
    have hn1 := (Finset.mem_erase.mp ht).1
    have hn0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    by_contra! low
    rcases (show f i = 0 ∨ f i = 1 by omega) with h | h
    · exact hn0 (by simp [h])
    · exact hn1 (by simp [h])
  refine ⟨f 0, f 1, f 2, f 3, bounds 0,
    f.strictMono (by decide : (0 : Fin 4) < 1), f.strictMono (by decide : (1 : Fin 4) < 2),
    f.strictMono (by decide : (2 : Fin 4) < 3), (member 3).2, ?_⟩
  have fInB (i : Fin 4) : (f i : ZMod 110) ∈ B :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (member i).1)
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    by_cases hw1 : w = 1
    · exact Or.inr (Or.inl hw1)
    have ht : w ∈ T := Finset.mem_erase.mpr ⟨hw1, Finset.mem_erase.mpr ⟨hw0, hw⟩⟩
    have hrange : w.val ∈ Set.range f := by
      dsimp only [f]
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨w, ht, rfl⟩
    obtain ⟨i, hi⟩ := hrange
    have hwf : w = (f i : ZMod 110) := by rw [hi, ZMod.natCast_zmod_val]
    right; right
    fin_cases i
    · exact Or.inl hwf
    · exact Or.inr (Or.inl hwf)
    · exact Or.inr (Or.inr (Or.inl hwf))
    · exact Or.inr (Or.inr (Or.inr hwf))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [h0, h1, fInB 0, fInB 1, fInB 2, fInB 3]

end Mod110.Ordered

#print axioms Mod110.Ordered.exists_next_by_val
#print axioms Mod110.Ordered.exists_tail_four
