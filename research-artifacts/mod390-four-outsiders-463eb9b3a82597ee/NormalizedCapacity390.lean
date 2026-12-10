import Ring390FourClosed
import Capacity390

namespace Mod390

/-- A normalized nine-point set with four outsiders and nonunit pair differences
exceeds a centered projection capacity in the registered sense. -/
theorem normalized_four_outsiders_overCapacity {A : Finset V} (hcard : A.card = 9)
    (h0 : 0 ∈ A) (h3 : 3 ∈ A) (hfour : 4 ≤ (A.filter fun x => x.val % 3 ≠ 0).card)
    (hnonunit : ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) : OverCapacity A :=
  overCapacity_of_collision (Ring390.Four.normalized hcard h0 h3 hfour hnonunit)

#print axioms normalized_four_outsiders_overCapacity

end Mod390
