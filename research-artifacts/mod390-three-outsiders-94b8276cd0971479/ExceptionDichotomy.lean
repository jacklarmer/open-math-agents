import ExceptionContract
import ExceptionClosed

namespace Mod130.Except

/-- Every internally centered-unique six-set in ℤ/130 containing 0 and 1
has full difference coverage, or it misses at most one signed pair and has
full coverage after each anchor's differences are shifted by twice the anchor. -/
theorem dichotomy {B : Finset V} (size : B.card = 6)
    (zero : 0 ∈ B) (one : 1 ∈ B) (unique : InternalUnique B) :
    (∀ d : V, ∃ a ∈ B, Differences.Difference a (B.erase a) d) ∨
      ∃ g : V,
        (∀ d : V, (∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d) → d = g ∨ d = -g) ∧
        (∀ z : V, ∃ a ∈ B, Differences.Difference a (B.erase a) (z - 2*a)) :=
  dichotomy_of_verify Cert.closed size zero one unique

#print axioms dichotomy
end Mod130.Except
