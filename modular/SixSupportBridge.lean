import SixDifference
import SixMultipleLift

namespace Mod110

theorem internalUnique_iff_noCollision {B : Finset V} :
    Mod330.InternalUnique B ↔ ¬ Collision B := by
  constructor
  · rintro h ⟨a, ha, S, hS, T, hT, hne, heq⟩
    exact hne (h a ha S hS T hT heq)
  · intro h a ha S hS T hT heq
    by_contra hne
    exact h ⟨a, ha, S, hS, T, hT, hne, heq⟩

theorem internalUnique_mono {B C : Finset V} (h : Mod330.InternalUnique B) (hC : C ⊆ B) :
    Mod330.InternalUnique C := by
  intro a ha S hS T hT
  exact h a (hC ha) S (hS.trans (Finset.erase_subset_erase a hC))
    T (hT.trans (Finset.erase_subset_erase a hC))

theorem uniqueSums_of_internalUnique {B X : Finset V} {a : V}
    (h : Mod330.InternalUnique B) (ha : a ∈ B) (hX : X ⊆ B.erase a) :
    Bits.UniqueSums a X :=
  Bits.unique_of_no_collision (internalUnique_iff_noCollision.mp h) ha hX

/-- A difference supported on a partial set is also supported on the entire set
with the center removed. -/
theorem sameDifference_of_difference {B X : Finset V} {a d : V}
    (hX : X ⊆ B.erase a) (h : Differences.Difference a X d) : Mod330.SameDifference a B d := by
  obtain ⟨S, hS, T, hT, heq⟩ := h
  exact ⟨S, hS.trans hX, T, hT.trans hX, heq⟩

/-- Every correctly tracked partial difference mask omits a difference absent
from the full centered set. -/
theorem missingDifference_bit_false {m : ℕ} {B X : Finset V} {a d : V}
    (h : ∀ b ∈ B, ¬ Mod330.SameDifference b B d) (ha : a ∈ B)
    (hX : X ⊆ B.erase a) (hm : Differences.TracksD m a X) : m.testBit d.val = false := by
  apply Bool.eq_false_iff.mpr
  exact fun hbit => h a ha (sameDifference_of_difference hX ((hm.2 d).mp hbit))

#print axioms internalUnique_iff_noCollision
#print axioms internalUnique_mono
#print axioms uniqueSums_of_internalUnique
#print axioms sameDifference_of_difference
#print axioms missingDifference_bit_false

end Mod110
