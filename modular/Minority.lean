import Basic

namespace Mod330

private def parityMap : V →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 330) (ZMod 2)

private theorem val_parityMap (x : V) : (parityMap x).val = x.val % 2 := by
  rw [parityMap, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]

/-- Multiplying by a unit preserves the two parity classes after recentering. -/
theorem unit_center_even_iff (u : Vˣ) (x t : V) :
    ((u : V) * (x-t)).val % 2 = 0 ↔ x.val % 2 = t.val % 2 := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hu : parityMap (u : V) = 1 :=
    (h01 _).resolve_left (u.isUnit.map parityMap).ne_zero
  rw [← val_parityMap, ← val_parityMap, ← val_parityMap, map_mul, map_sub, hu, one_mul]
  change (parityMap x - parityMap t).val = (0 : ZMod 2).val ↔ _
  rw [(ZMod.val_injective 2).eq_iff, (ZMod.val_injective 2).eq_iff, sub_eq_zero]

/-- A generating nine-set containing zero meets both parity classes, and a pivot can
be chosen from a class of at most four elements. -/
theorem exists_minority_pivot {A : Finset V} (hA : Bad A) :
    ∃ t ∈ A, ∃ s ∈ A, t.val % 2 ≠ s.val % 2 ∧
      (A.filter fun x => x.val % 2 = t.val % 2).card ≤ 4 := by
  obtain ⟨hcard, hz, hgen, _, _⟩ := hA
  obtain ⟨b, hb, hodd⟩ : ∃ b ∈ A, b.val % 2 ≠ 0 := by
    by_contra! hall
    have hsub : AddSubgroup.closure (A : Set V) ≤ parityMap.toAddMonoidHom.ker := by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      change parityMap x = 0
      apply ZMod.val_injective 2
      rw [val_parityMap, hall x hx]
      rfl
    rw [hgen] at hsub
    have hone := hsub (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
    change parityMap 1 = 0 at hone
    simp at hone
  have hzero : (0 : V).val % 2 = 0 := by decide
  by_cases hsmall : (A.filter fun x => x.val % 2 = 0).card ≤ 4
  · exact ⟨0, hz, b, hb, by omega, by simpa only [hzero] using hsmall⟩
  · have hsplit := A.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
    have heq : (A.filter fun x => x.val % 2 = b.val % 2) =
        A.filter fun x => ¬ x.val % 2 = 0 := by
      ext x
      simp only [Finset.mem_filter]
      apply and_congr_right
      intro _
      omega
    exact ⟨b, hb, 0, hz, by omega, by rw [heq]; omega⟩

#print axioms unit_center_even_iff
#print axioms exists_minority_pivot

end Mod330
