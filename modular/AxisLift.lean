import CapacityIff

namespace Mod330

/-- Projection from the original group to the quotient of order 110. -/
def axisProj : V →+* ZMod 110 := ZMod.castHom (by decide : 110 ∣ 330) (ZMod 110)

theorem axisProj_val (z : V) : (axisProj z).val = z.val % 110 := by
  rw [show axisProj z = (z.val : ZMod 110) by rw [axisProj, ZMod.castHom_apply, ZMod.cast_eq_val]]
  exact ZMod.val_natCast _ _

def axisCentered (a : ZMod 110) (S : Finset (ZMod 110)) : ZMod 110 :=
  ∑ x ∈ S, (x-a)

/-- Every projected fiber has at most three subsets. Choose one preimage of
each point in the projected set so that this also works for noninjective projections. -/
theorem axis_fiber_le_three {A : Finset V} (hA : Bad A) {a : ZMod 110}
    (ha : a ∈ A.image axisProj) (r : ZMod 110) :
    (((A.image axisProj).erase a).powerset.filter fun S => axisCentered a S = r).card ≤ 3 := by
  classical
  let pick (y : ZMod 110) : V :=
    if hy : y ∈ A.image axisProj then Classical.choose (Finset.mem_image.mp hy) else 0
  have hp {y : ZMod 110} (hy : y ∈ A.image axisProj) :
      pick y ∈ A ∧ axisProj (pick y) = y := by
    simp only [pick, dif_pos hy]
    exact Classical.choose_spec (Finset.mem_image.mp hy)
  let bucket := (A.erase (pick a)).powerset.filter fun T =>
    (centeredSum (pick a) T).val % 110 = r.val
  have bound : bucket.card ≤ 3 := by
    by_contra! hb
    exact hA.2.2.2.2 (violation_collision ⟨pick a, (hp ha).1, 110, by decide,
      by decide, r.val, r.val_lt, hb⟩)
  apply le_trans _ bound
  apply Finset.card_le_card_of_surjOn (fun T : Finset V => T.image axisProj)
  intro S hS
  obtain ⟨hs, hr⟩ := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hs
  have hm {x : ZMod 110} (hx : x ∈ S) : x ∈ A.image axisProj :=
    (Finset.mem_erase.mp (hsub hx)).2
  let T := S.image pick
  have recover : T.image axisProj = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rwa [(hp (hm hx)).2]
    · intro hy
      exact Finset.mem_image.mpr ⟨pick y, Finset.mem_image_of_mem _ hy, (hp (hm hy)).2⟩
  refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, recover⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_erase.mpr ⟨?_, (hp (hm hx)).1⟩
    intro he
    exact (Finset.mem_erase.mp (hsub hx)).1
      (((hp (hm hx)).2.symm.trans (congrArg axisProj he)).trans (hp ha).2)
  · have hsum : axisProj (centeredSum (pick a) T) = axisCentered a S := by
      unfold centeredSum axisCentered
      rw [map_sum]
      change (∑ x ∈ S.image pick, axisProj (x-pick a)) = _
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro x hx
        rw [map_sub, (hp (hm hx)).2, (hp ha).2]
      · intro x hx y hy heq
        exact ((hp (hm hx)).2.symm.trans (congrArg axisProj heq)).trans (hp (hm hy)).2
    rw [← axisProj_val, hsum, hr]

/-- Four distinct projected subsets with the same centered sum exclude a
collision-free lift. The subsets may lie in any part of the projected profile. -/
theorem axis_four_subsets {A : Finset V} (hA : Bad A) {a : ZMod 110}
    (ha : a ∈ A.image axisProj) (S : Fin 4 → Finset (ZMod 110))
    (hi : Function.Injective S) (hsub : ∀ i, S i ⊆ (A.image axisProj).erase a)
    (heq : ∀ i, axisCentered a (S i) = axisCentered a (S 0)) : False := by
  let r := axisCentered a (S 0)
  let bucket := ((A.image axisProj).erase a).powerset.filter fun T => axisCentered a T = r
  have four : (Finset.univ : Finset (Fin 4)).card ≤ bucket.card := by
    apply Finset.card_le_card_of_injOn S
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub i), heq i⟩
    · exact hi.injOn
  have cap : bucket.card ≤ 3 := axis_fiber_le_three hA ha r
  simp only [Finset.card_univ, Fintype.card_fin] at four
  omega

end Mod330

#print axioms Mod330.axis_fiber_le_three
#print axioms Mod330.axis_four_subsets
