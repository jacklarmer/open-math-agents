import ExceptionSound
import ExceptionLeaf

namespace Mod130.Except

/-- Every normalized internally unique six-set either covers all centered differences
or covers all twice-center translates while missing at most one signed pair. -/
theorem dichotomy_of_verify (checked : verify = true) {B : Finset V} (size : B.card = 6)
    (zero : 0 ∈ B) (one : 1 ∈ B) (unique : InternalUnique B) :
    (∀ d : V, ∃ a ∈ B, Differences.Difference a (B.erase a) d) ∨
      ∃ g : V,
        (∀ d : V, (∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d) → d = g ∨ d = -g) ∧
        (∀ z : V, ∃ a ∈ B, Differences.Difference a (B.erase a) (z - 2*a)) := by
  classical
  by_cases all : ∀ d : V, ∃ a ∈ B, Differences.Difference a (B.erase a) d
  · exact Or.inl all
  · push Not at all
    obtain ⟨d, missing⟩ := all
    obtain ⟨rs, ok, points, leaf, incomplete⟩ := verify_sound checked size zero one unique missing
    exact Or.inr (leaf_sound ok points leaf incomplete)

#print axioms dichotomy_of_verify
end Mod130.Except
