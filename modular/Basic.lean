import Mathlib

/-!
The finite problem and its earlier numerical evidence are described in parent-board
notes 596467 and 610354. The present definitions isolate the centered collision
needed by the registered modulus-330 child.
-/

namespace Mod330

abbrev V := ZMod 330

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

def Bad (A : Finset V) : Prop :=
  A.card = 9 ∧ 0 ∈ A ∧ AddSubgroup.closure (A : Set V) = ⊤ ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) ∧ ¬ Collision A

def CapacityViolation (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 330 ∧ ∃ r < d,
    330 / d < ((A.erase a).powerset.filter fun S => (centeredSum a S).val % d = r).card

theorem collision_violation {A : Finset V} (h : Collision A) : CapacityViolation A := by
  rcases h with ⟨a, ha, s, hs, t, ht, hne, heq⟩
  refine ⟨a, ha, 330, by decide, by decide, (centeredSum a s).val, (centeredSum a s).val_lt, ?_⟩
  have hs' : s ∈ (A.erase a).powerset.filter
      (fun u => (centeredSum a u).val % 330 = (centeredSum a s).val) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,
      Nat.mod_eq_of_lt (centeredSum a s).val_lt⟩
  have ht' : t ∈ (A.erase a).powerset.filter
      (fun u => (centeredSum a u).val % 330 = (centeredSum a s).val) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,
      by rw [← heq]; exact Nat.mod_eq_of_lt (centeredSum a s).val_lt⟩
  exact Finset.one_lt_card.mpr ⟨s, hs', t, ht', hne⟩

end Mod330
