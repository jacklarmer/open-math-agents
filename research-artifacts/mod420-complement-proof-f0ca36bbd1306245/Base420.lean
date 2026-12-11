import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace Mod420

abbrev V := ZMod 420

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (B : Finset V) : Prop :=
  ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

def NonunitPairs (A : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)

def InternalUnique (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, centeredSum a S = centeredSum a T → S = T

theorem internalUnique_iff_noCollision {B : Finset V} : InternalUnique B ↔ ¬ Collision B := by
  constructor
  · rintro h ⟨a, ha, S, hS, T, hT, different, equal⟩
    exact different (h a ha S hS T hT equal)
  · intro h a ha S hS T hT equal
    by_contra different
    exact h ⟨a, ha, S, hS, T, hT, different, equal⟩

end Mod420
