import Np390ThirdPoint390
import Np390PivotEscape390

namespace Mod390.NoPivot

/-- Six normalized triples suffice to cover the whole generating, nonunit-modulo-130 branch. -/
theorem collision_of_six_triples
    (checked : ∀ g b, ThirdSeed g b → ∀ B : Finset V, B.card=9 →
      0∈B → (g : V)∈B → b∈B → Compatible B → Collision B)
    (A : Finset V) (hc : A.card=9) (h0 : 0∈A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (hA : Compatible A) : Collision A := by
  apply collision_of_two_pivots _ A hc h0 hg hA
  intro g hp B size zero pivot compatible
  by_contra unique
  obtain ⟨z,hz,h5⟩ := exists_outside_five size zero unique
  obtain ⟨u,t,b,hb,h0',hg',hb'⟩ := normalize_third_point hp zero pivot compatible hz h5
  apply unique
  apply (collision_affine u t B).mp
  exact checked g b hb _ (by simpa using size) h0' hg' hb' (compatible_affine u t compatible)

end Mod390.NoPivot

#print axioms Mod390.NoPivot.collision_of_six_triples
