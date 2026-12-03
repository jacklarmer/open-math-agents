import AxisProfiles
import AxisLift
import CrossGrid

namespace Mod330

open AxisProfiles

private theorem covered_axis_values : ∀ z : R,
    z.val % 2 = 1 → (z.val % 5 = 0 ∨ z.val % 11 = 0) →
      z ∈ (entries.map Prod.snd).toFinset := by decide +kernel

/-- The true normalized candidate projects to a nine-point profile containing
both anchors, with all eight nonzero points on the two admissible axes. -/
theorem projected_axis_profile {B : Finset V} (hB : Bad B)
    (heven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (h5 : (5 : V) ∈ B) (hmin : CrossGcdMin B 5) :
    let P := B.image axisProj
    P ⊆ (entries.map Prod.snd).toFinset ∧ (0 : R) ∈ P ∧ (5 : R) ∈ P ∧ P.card = 9 := by
  dsimp only
  have he := cross_grid_even_singleton hB heven hmin (by decide)
  refine ⟨?_, Finset.mem_image.mpr ⟨0, hB.2.1, map_zero _⟩,
    Finset.mem_image.mpr ⟨5, h5, by
      apply ZMod.val_injective 110
      exact (axisProj_val (5 : V)).trans (by decide)⟩, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    by_cases hxe : x.val % 2 = 0
    · have hz : x ∈ B.filter fun y => y.val % 2 = 0 := Finset.mem_filter.mpr ⟨hx, hxe⟩
      rw [he, Finset.mem_singleton] at hz
      rw [hz, map_zero]
      decide
    · have hxodd : x.val % 2 = 1 := by omega
      have hcoord := grid_cross_agree 0 x (by change 0 % 2 ≠ x.val % 2; omega)
        (hmin 0 hB.2.1 (by decide) x hx hxodd)
      apply covered_axis_values
      · rwa [axisProj_val, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 110)]
      · rw [axisProj_val, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 110),
          Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 110)]
        rcases hcoord with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
  · rw [Finset.card_image_of_injOn]
    · exact hB.1
    · intro x hx y hy eq
      apply grid_same_mod110_eq hB hx hy
      simpa only [axisProj_val] using congrArg ZMod.val eq

private theorem axis_witness_impossible {B : Finset V} (hB : Bad B) (w : Witness)
    (hw : w.Valid) (hsub : decode w.support ⊆ B.image axisProj) : False := by
  obtain ⟨ha, hfour, hparts⟩ := hw
  have hcap := axis_fiber_le_three hB (hsub ha) w.residue
  have hle : w.parts.card ≤ (((B.image axisProj).erase w.center).powerset.filter
      fun S => axisCentered w.center S = w.residue).card := by
    apply Finset.card_le_card
    intro S hS
    obtain ⟨hs, hr⟩ := hparts S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (hs.trans (Finset.erase_subset_erase w.center hsub)), hr⟩
  omega

/-- The normalized least opposite-parity gcd cannot be five. -/
theorem exclude_global_five {B : Finset V} (hB : Bad B)
    (heven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (h5 : (5 : V) ∈ B) (hmin : CrossGcdMin B 5) : False := by
  obtain ⟨hsub, hzero, hf, hc⟩ := projected_axis_profile hB heven h5 hmin
  obtain ⟨l, hl, hprofile⟩ := exists_profile hsub hzero hf hc
  obtain ⟨w, hw, hmask⟩ := exists_witness hl
  exact axis_witness_impossible hB w hw ((decode_mono hmask).trans hprofile)

end Mod330

#print axioms Mod330.projected_axis_profile
#print axioms Mod330.exclude_global_five
