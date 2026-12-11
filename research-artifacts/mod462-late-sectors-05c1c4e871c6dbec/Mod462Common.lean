import Base462

namespace Mod462

def InternalUnique (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ S ⊆ A.erase a, ∀ T ⊆ A.erase a,
    centeredSum a S = centeredSum a T → S = T

end Mod462
