import Base420

namespace Mod420.Eight

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def points : Finset V := {0, 3, 5, 9, 21, 45, 93, 185}

/-- Each anchor gives all 128 possible subsets different centered sums. -/
theorem distinctSums : ∀ a ∈ points,
    ((points.erase a).powerset.image (centeredSum a)).card = 128 := by decide +kernel

theorem generatingExample : points.card = 8 ∧ (0 : V) ∈ points ∧
    AddSubgroup.closure (points : Set V) = ⊤ ∧ NonunitPairs points ∧ InternalUnique points := by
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
  · have pairs : ∀ a ∈ points, ∀ b ∈ points, ¬ (b-a).val.Coprime 420 := by decide +kernel
    intro a ha b hb hu
    apply pairs a ha b hb
    apply (ZMod.isUnit_iff_coprime (b-a).val 420).mp
    simpa only [ZMod.natCast_zmod_val] using hu
  · intro a ha S hS T hT heq
    have card : (points.erase a).powerset.card = 128 := by
      rw [Finset.card_powerset, Finset.card_erase_of_mem ha, show points.card = 8 by decide]
      decide
    exact (Finset.card_image_iff.mp ((distinctSums a ha).trans card.symm))
      (Finset.mem_powerset.mpr hS) (Finset.mem_powerset.mpr hT) heq

end Mod420.Eight

#print axioms Mod420.Eight.distinctSums
#print axioms Mod420.Eight.generatingExample
