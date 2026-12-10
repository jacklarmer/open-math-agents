import FinalCases390
import Ring390FourNumeric
import Np390TriplesStandalone

theorem Mod390.registry_capacity_via_triples (A : Finset (ZMod 390)) (hc : A.card = 9) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set (ZMod 390)) = ⊤)
    (hn : ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) : Mod390.OverCapacity A :=
  Mod390.registry_of_certificates Ring390.Four.Numeric.verified
    Mod390.NoPivot.collision_of_nonunit130_pairs_via_triples A hc h0 hg hn

#print axioms Mod390.registry_capacity_via_triples
