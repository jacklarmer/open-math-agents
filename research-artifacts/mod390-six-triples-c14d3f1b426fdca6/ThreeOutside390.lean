import Same390
import Monochrome
import OutsideThree
import Mixed390

namespace Mod390

/-- On a collision-free six-set, one globally missing difference determines the
only two possible missing differences. In that case the two-outsider mixed shifts
are all covered. These are the finite facts needed from the mod-130 enumeration. -/
def SixCriterion : Prop := ∀ B : Finset Mod130.V,
  B.card = 6 → 0 ∈ B → 1 ∈ B → Mod130.InternalUnique B →
  ∀ d : Mod130.V, d ≠ 0 →
  (∀ a ∈ B, ¬ Mod130.Differences.Difference a (B.erase a) d) →
  (∀ j : Mod130.V, (∀ a ∈ B, ¬ Mod130.Differences.Difference a (B.erase a) j) →
    SignedStep d j) ∧
  (∀ s : Mod130.V, ∃ a ∈ B, Mod130.Differences.Difference a (B.erase a) (s-2*a))

/-- The finite quotient criterion precludes a normalized nine-set with three
outsiders. In the mixed case the sum of two outsiders gives a collision; in the
single-coset case three outsiders would form a signed monochromatic triangle. -/
theorem three_outside_of_six_certificate (certificate : SixCriterion)
    {A : Finset V} (hcard : A.card = 9) (h0 : 0 ∈ A) (h3 : 3 ∈ A)
    (hthree : (A.filter fun x => x.val%3 ≠ 0).card = 3) : Collision A := by
  by_contra hfree
  obtain ⟨B, hBcard, hB0, hB1, hunique, hB⟩ := six_zero_part hcard h0 h3 hfree hthree
  obtain ⟨c,hc,x,y,hne,hx,hy⟩ := outside_three_pair hthree
  have hd : y-x ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨single,cover⟩ := certificate B hBcard hB0 hB1 hunique (y-x) hd
    (same_class_missing hfree hB hc hx hy hne)
  rcases outside_three_alternatives hthree with mixed | mono
  · obtain ⟨u,hu,v,hv,h1,h2⟩ := mixed
    exact hfree (mixed_outsider_collision hB hu hv h1 h2 cover)
  · obtain ⟨t,ht,i,j,k,hij,hjk,hik,hi,hj,hk⟩ := mono
    exact no_monochrome_triple_130 hd
      (single (j-i) (same_class_missing hfree hB ht hi hj hij))
      (single (k-j) (same_class_missing hfree hB ht hj hk hjk))
      (single (k-i) (same_class_missing hfree hB ht hi hk hik))

end Mod390

#print axioms Mod390.three_outside_of_six_certificate
