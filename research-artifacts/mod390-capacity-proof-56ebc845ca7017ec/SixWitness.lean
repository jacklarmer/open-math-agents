import Mod130Common

namespace Mod130

/-- Each of the six anchors has 32 distinct centered subset sums. -/
def sixWitness : Finset V := {0, 1, 3, 7, 15, 31}

theorem sixWitness_size_and_unique : sixWitness.card = 6 ∧ InternalUnique sixWitness := by
  have cards : ∀ a ∈ sixWitness,
      (((sixWitness.erase a).powerset.image (centeredSum a)).card =
        (sixWitness.erase a).powerset.card) := by decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  intro a ha S hS T hT h
  exact (Finset.card_image_iff.mp (cards a ha))
    (Finset.mem_powerset.mpr hS) (Finset.mem_powerset.mpr hT) h

end Mod130

#print axioms Mod130.sixWitness_size_and_unique
