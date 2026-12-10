import Coset390

namespace Mod390

def InternalUnique (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a,
    centeredSum a S = centeredSum a T → S = T

def Nonunit130Pairs (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, (b-a).val.gcd 130 ≠ 1

end Mod390
