import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace Mod462

abbrev V := ZMod 462

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (B : Finset V) : Prop :=
  ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

end Mod462
