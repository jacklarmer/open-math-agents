import LargeRoots

namespace Mod330

private theorem difference_mod_zero {d : ℕ} [NeZero d] (hd : d ∣ 330) (x t : V) :
    (x - t).val % d = 0 ↔ x.val % d = t.val % d := by
  let f : V →+* ZMod d := ZMod.castHom hd _
  have value (y : V) : (f y).val = y.val % d := by
    dsimp only [f]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  calc
    (x - t).val % d = 0 ↔ (f x - f t).val = (0 : ZMod d).val := by
      rw [← map_sub, value, ZMod.val_zero]
    _ ↔ f x = f t := (ZMod.val_injective d).eq_iff.trans sub_eq_zero
    _ ↔ x.val % d = t.val % d := by rw [← (ZMod.val_injective d).eq_iff, value, value]

/-- A common lower gcd bound for every even-to-odd pair must be below eleven.
Choose a nonzero even residue. It lies outside the zero class modulo eleven,
so all three odd multiples of eleven share its class modulo fifteen. This would
put four points in a class with capacity three. -/
theorem global_cross_gcd_lt_eleven {A : Finset V} {g : ℕ} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hcross : ∀ t ∈ A, t.val % 2 = 0 → ∀ x ∈ A, x.val % 2 = 1 → g ≤ (x-t).val.gcd 330) :
    g < 11 := by
  by_contra! hg
  have hmin (x : V) (hx : x ∈ A) (ho : x.val % 2 = 1) : g ≤ x.val.gcd 330 := by
    simpa using hcross 0 hA.2.1 (by decide) x hx ho
  have mid := normalized_mid_root hA heven hmin hg
  obtain ⟨t, ht, he, ht0⟩ : ∃ t ∈ A, t.val % 2 = 0 ∧ t ≠ 0 := by
    by_contra! hall
    have hsub : (A.filter fun t => t.val % 2 = 0) ⊆ ({0} : Finset V) := by
      intro t ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_singleton.mpr (hall t ht he)
    simpa [mid.even_card] using Finset.card_le_card hsub
  have ht11 : t.val % 11 ≠ 0 := by
    intro h
    have hm : t ∈ A.filter fun z => z.val % 2 = 0 ∧ (z.val % 11 = 0 ∨ z.val % 15 = 0) :=
      Finset.mem_filter.mpr ⟨ht, he, Or.inl h⟩
    rw [mid.even_in_classes, Finset.mem_singleton] at hm
    exact ht0 hm
  have tnot : t ∉ midOddMultiples A 11 := by
    intro hm
    have := (Finset.mem_filter.mp hm).2.1
    omega
  have subset : insert t (midOddMultiples A 11) ⊆ A.filter (fun x => x.val % 15 = t.val % 15) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxo
    · exact Finset.mem_filter.mpr ⟨ht, rfl⟩
    obtain ⟨hx, hpar, hx11⟩ := Finset.mem_filter.mp hxo
    have hdpar : (x-t).val % 2 = 1 := by
      have hn : (x-t).val % 2 ≠ 0 := fun h =>
        (by omega : x.val % 2 ≠ t.val % 2) ((difference_mod_zero (d := 2) (by decide) x t).mp h)
      omega
    have hc := odd_mid_val_classes hdpar (hg.trans (hcross t ht he x hx hpar))
    refine Finset.mem_filter.mpr ⟨hx, ?_⟩
    rcases hc with h11 | h15
    · have heq := (difference_mod_zero (d := 11) (by decide) x t).mp h11
      exact (ht11 (heq.symm.trans hx11)).elim
    · exact (difference_mod_zero (d := 15) (by decide) x t).mp h15
  have lower := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem tnot, mid.odd_eleven_card] at lower
  have upper := Pruning.bad_residue_bound hA (15,3) (by decide) (t.val % 15)
  change (A.filter fun x => x.val % 15 = t.val % 15).card ≤ 3 at upper
  omega

end Mod330

#print axioms Mod330.global_cross_gcd_lt_eleven
