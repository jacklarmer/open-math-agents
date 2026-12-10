import ThreeOutside390
import ExceptionSound
import ExceptionLeaf

namespace Mod390

theorem sixCriterion_of_checked (hc : Mod130.Except.verify = true) : SixCriterion := by
  intro B hB h0 h1 hU d _ missing
  obtain ⟨rs, hrows, hpoints, hleaf, hnf⟩ := Mod130.Except.verify_sound hc hB h0 h1 hU missing
  obtain ⟨g, signs, shifted⟩ := Mod130.Except.leaf_sound hrows hpoints hleaf hnf
  refine ⟨?_, shifted⟩
  intro j missj
  rcases signs d missing with eq | eq <;> rw [eq]
  · exact signs j missj
  · simpa only [SignedStep, neg_neg, or_comm] using signs j missj

/-- The exact normalized three-outsider theorem follows from a closed Boolean
computation on anchored six-sets in `Z/130`. -/
theorem three_outside_of_checked (hc : Mod130.Except.verify = true)
    {A : Finset V} (hcard : A.card = 9) (h0 : 0 ∈ A) (h3 : 3 ∈ A)
    (hthree : (A.filter fun x => x.val%3 ≠ 0).card = 3) : Collision A :=
  three_outside_of_six_certificate (sixCriterion_of_checked hc) hcard h0 h3 hthree

end Mod390

#print axioms Mod390.sixCriterion_of_checked
#print axioms Mod390.three_outside_of_checked
