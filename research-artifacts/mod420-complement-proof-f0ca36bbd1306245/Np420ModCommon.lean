import Base420

namespace Mod420

def Nonunit140Pairs (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, (b-a).val.gcd 140 ≠ 1

end Mod420
