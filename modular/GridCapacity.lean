import Pruning

namespace Mod330

/-- The projected subset-sum capacity allows at most two points per class mod 55. -/
theorem grid_mod55_le_two {B : Finset V} (hB : Bad B) (r : ℕ) :
    (B.filter fun x => x.val % 55 = r).card ≤ 2 :=
  Pruning.bad_residue_bound hB (55, 2) (by decide) r

/-- At modulus 110, the same capacity allows just one point in each class. -/
theorem grid_mod110_le_one {B : Finset V} (hB : Bad B) (r : ℕ) :
    (B.filter fun x => x.val % 110 = r).card ≤ 1 :=
  Pruning.bad_residue_bound hB (110, 1) (by decide) r

theorem grid_same_mod110_eq {B : Finset V} (hB : Bad B) {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (h : x.val % 110 = y.val % 110) : x = y :=
  Finset.card_le_one.mp (grid_mod110_le_one hB (y.val % 110)) x
    (Finset.mem_filter.mpr ⟨hx, h⟩) y (Finset.mem_filter.mpr ⟨hy, rfl⟩)

/-- Coordinates modulo 5 and 11 determine a single class modulo 55, so every
grid cell inherits the capacity bound even after restricting to a subset. -/
theorem grid_cell_le_two {B O : Finset V} (hB : Bad B) (hO : O ⊆ B) (r c : ℕ) :
    (O.filter fun x => x.val % 5 = r ∧ x.val % 11 = c).card ≤ 2 := by
  let cell := O.filter fun x => x.val % 5 = r ∧ x.val % 11 = c
  change cell.card ≤ 2
  obtain he | ⟨a, ha⟩ := cell.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨_, ha5, ha11⟩ := Finset.mem_filter.mp ha
  apply le_trans (Finset.card_le_card ?_) (grid_mod55_le_two hB (a.val % 55))
  intro x hx
  obtain ⟨hxO, hx5, hx11⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hO hxO, ?_⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (m := 5) (n := 11) (by decide)).mp
    ⟨hx5.trans ha5.symm, hx11.trans ha11.symm⟩

#print axioms grid_mod55_le_two
#print axioms grid_mod110_le_one
#print axioms grid_same_mod110_eq
#print axioms grid_cell_le_two

end Mod330
