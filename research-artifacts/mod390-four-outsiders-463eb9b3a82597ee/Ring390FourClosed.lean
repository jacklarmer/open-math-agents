import Ring390FourNumeric
import Ring390FourSharp

namespace Ring390.Four

/-- Every nine-element subset of ℤ/390 containing 0 and 3 with at least
four nonmultiples of three and only nonunit pair differences has a
collision between distinct centered subset sums at one of its points. -/
theorem normalized {A : Finset V} (hcard : A.card = 9) (h0 : 0 ∈ A) (h3 : 3 ∈ A)
    (hfour : 4 ≤ (A.filter fun x => x.val % 3 ≠ 0).card)
    (hnonunit : ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) : Collision A :=
  verify_sound Numeric.verified hcard h0 h3 hfour hnonunit

theorem sharp_maximum : IsGreatest realizedSizes 8 :=
  sharp_of_verified Numeric.verified

#print axioms normalized
#print axioms sharp_maximum

end Ring390.Four
