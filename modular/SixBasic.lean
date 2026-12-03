import Mathlib

namespace Mod110

abbrev V := ZMod 110

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

end Mod110
