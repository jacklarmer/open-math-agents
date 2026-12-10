import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace Ring390

abbrev V := ZMod 390

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (B : Finset V) : Prop :=
  ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

def InternalUnique (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a,
    centeredSum a S = centeredSum a T → S = T

end Ring390
