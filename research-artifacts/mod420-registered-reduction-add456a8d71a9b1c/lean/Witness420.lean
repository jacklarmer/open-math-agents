import Capacity420
import Mathlib.Data.ZMod.Units

namespace Mod420.Witness

/-- An eight-point generating set in the cyclic group of order 420. -/
def points : Finset V := {0,3,5,9,21,45,93,185}

theorem eight_point_witness : points.card = 8 ∧ (0 : V) ∈ points ∧
    AddSubgroup.closure (points : Set V) = ⊤ ∧ NonunitPairs points ∧
    ¬ OverCapacity points := by
  have counts : ∀ a ∈ points, ((points.erase a).powerset.image (centeredSum a)).card =
      (points.erase a).powerset.card := by decide +kernel
  have bad : ∀ a ∈ points, ∀ b ∈ points, ¬ (b-a).val.Coprime 420 := by decide +kernel
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · let G := AddSubgroup.closure (points : Set V)
    have three : (3 : V) ∈ G := AddSubgroup.subset_closure (show (3 : V) ∈ points by decide)
    have five : (5 : V) ∈ G := AddSubgroup.subset_closure (show (5 : V) ∈ points by decide)
    have one : (1 : V) ∈ G := by
      have h := G.sub_mem (G.add_mem three three) five
      rwa [show (3 : V) + 3 - 5 = 1 by decide] at h
    apply top_unique
    intro x _
    simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using G.nsmul_mem one x.val
  · intro a ha b hb unit
    apply bad a ha b hb
    apply (ZMod.isUnit_iff_coprime (b-a).val 420).mp
    simpa only [ZMod.natCast_zmod_val] using unit
  · intro overflow
    obtain ⟨a,ha,S,hs,T,ht,distinct,equal⟩ := collision_of_overCapacity overflow
    exact distinct ((Finset.card_image_iff.mp (counts a ha)) (Finset.mem_powerset.mpr hs)
      (Finset.mem_powerset.mpr ht) equal)

end Mod420.Witness

#print axioms Mod420.Witness.eight_point_witness
