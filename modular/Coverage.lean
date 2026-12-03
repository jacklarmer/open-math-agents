import Basic

namespace Mod330

/-- Every proper partial witness extends by its lowest-valued missing residue.
All subsequent missing residues lie strictly above this choice. -/
theorem exists_next_by_val {A W : Finset V} (hin : W ⊆ A) (hcard : W.card < A.card) :
    ∃ x ∈ A, x ∉ W ∧ insert x W ⊆ A ∧ (insert x W).card = W.card + 1 ∧
      ∀ y ∈ A, y ∉ insert x W → x.val < y.val := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (A \ W) ZMod.val
    (Finset.sdiff_nonempty_of_card_lt_card hcard)
  obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.mp hx
  refine ⟨x,hxA,hxW,Finset.insert_subset hxA hin,Finset.card_insert_of_notMem hxW,?_⟩
  intro y hy hyout
  have hnot : y ∉ W := fun h => hyout (Finset.mem_insert_of_mem h)
  have hne : x.val ≠ y.val := fun h => hyout ((ZMod.val_injective 330 h) ▸ Finset.mem_insert_self x W)
  exact lt_of_le_of_ne (hmin y (Finset.mem_sdiff.mpr ⟨hy,hnot⟩)) hne

/-- The ordered-residue kernel and the cyclic bit masks use this natural representative. -/
theorem raw_sub_val (x w : V) :
    (x.val + 330 - w.val) % 330 = (x-w).val := by
  have bound : w.val ≤ x.val + 330 := by have := w.val_lt; omega
  have h : ((x.val + 330 - w.val : ℕ) : V) = x-w := by
    rw [Nat.cast_sub bound, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [show ((330 : ℕ) : V) = 0 by decide, add_zero]
  rw [← h, ZMod.val_natCast]

theorem raw_gcd_ne_one {x w : V} (h : ¬ IsUnit (x-w)) :
    ((x.val + 330 - w.val) % 330).gcd 330 ≠ 1 := by
  rw [raw_sub_val]
  intro hc
  apply h
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (x-w).val 330).2 hc

theorem eligible_insert_of_bad {A W : Finset V} {x : V} (hA : Bad A) (hin : W ⊆ A)
    (hx : x ∈ A) (heven : (A.filter fun w => w.val % 2 = 0).card ≤ 4) :
    (∀ w ∈ W, ((x.val + 330 - w.val) % 330).gcd 330 ≠ 1) ∧
    ((insert x W).filter fun w => w.val % 2 = 0).card ≤ 4 := by
  refine ⟨fun w hw => raw_gcd_ne_one (hA.2.2.2.1 w (hin hw) x hx),?_⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.insert_subset hx hin))).trans heven

theorem room_for_even_insert {A W : Finset V} {x : V} (hA : Bad A) (hin : W ⊆ A)
    (hx : x ∈ A) (hfresh : x ∉ W) (hxe : x.val % 2 = 0)
    (heven : (A.filter fun w => w.val % 2 = 0).card ≤ 4) :
    (W.filter fun w => w.val % 2 = 0).card < 4 := by
  have bound := (eligible_insert_of_bad hA hin hx heven).2
  have hnot : x ∉ W.filter fun w => w.val % 2 = 0 := fun h => hfresh (Finset.mem_filter.mp h).1
  simp only [Finset.filter_insert, hxe, if_true, Finset.card_insert_of_notMem hnot] at bound
  omega

end Mod330

#print axioms Mod330.exists_next_by_val
#print axioms Mod330.raw_sub_val
#print axioms Mod330.raw_gcd_ne_one
#print axioms Mod330.eligible_insert_of_bad
#print axioms Mod330.room_for_even_insert
