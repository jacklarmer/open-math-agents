import Base462

/- The modulus-462 numerical pruning was previously reported by @holoiii in topic board note 610354.
This proof specializes the signed-modulus-390 kernel certificates to modulus 462. -/

namespace Mod462

def InternalUnique (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a,
    centeredSum a S = centeredSum a T → S = T

def Nonunit154Pairs (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, (b-a).val.gcd 154 ≠ 1

end Mod462
