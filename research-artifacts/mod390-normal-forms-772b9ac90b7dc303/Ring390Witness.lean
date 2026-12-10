import Mod390Common

namespace Ring390.Witness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def fourOutside : Finset V := {0, 3, 5, 13, 91, 175, 195, 351}
def fiveOutside : Finset V := {0, 3, 5, 25, 55, 125, 165, 169}

/-- A normalized collision-free eight-point example with a prescribed number of outsiders. -/
def Example (A : Finset V) (k : ℕ) : Prop :=
  A.card = 8 ∧ 0 ∈ A ∧ 3 ∈ A ∧ (A.filter fun x => x.val % 3 ≠ 0).card = k ∧
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) ∧ InternalUnique A

private theorem example_of_computations {A : Finset V} {k : ℕ}
    (hcard : A.card = 8 ∧ 0 ∈ A ∧ 3 ∈ A ∧ (A.filter fun x => x.val % 3 ≠ 0).card = k)
    (hgcd : ∀ a ∈ A, ∀ b ∈ A, ¬ (b-a).val.Coprime 390)
    (hinj : ∀ a ∈ A, ((A.erase a).powerset.image (centeredSum a)).card =
      (A.erase a).powerset.card) : Example A k := by
  refine ⟨hcard.1, hcard.2.1, hcard.2.2.1, hcard.2.2.2, ?_, ?_⟩
  · intro a ha b hb hu
    apply hgcd a ha b hb
    apply (ZMod.isUnit_iff_coprime (b-a).val 390).mp
    simpa only [ZMod.natCast_zmod_val] using hu
  · intro a ha S hS T hT heq
    exact (Finset.card_image_iff.mp (hinj a ha))
      (Finset.mem_powerset.mpr hS) (Finset.mem_powerset.mpr hT) heq

theorem fourOutside_example : Example fourOutside 4 := by
  apply example_of_computations <;> decide +kernel

theorem fiveOutside_example : Example fiveOutside 5 := by
  apply example_of_computations <;> decide +kernel

end Ring390.Witness

#print axioms Ring390.Witness.fourOutside_example
#print axioms Ring390.Witness.fiveOutside_example
