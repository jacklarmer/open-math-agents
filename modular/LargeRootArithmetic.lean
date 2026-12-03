import Basic

namespace Mod330

private theorem odd_gcd_cases : ∀ k : Fin 330, k.val % 2 = 1 →
    (33 ≤ k.val.gcd 330 → k.val % 11 = 0) ∧
    (11 ≤ k.val.gcd 330 → k.val % 11 = 0 ∨ k.val % 15 = 0) := by
  decide +kernel

theorem odd_large_val_eleven {x : V} (ho : x.val % 2 = 1) (h : 33 ≤ x.val.gcd 330) :
    x.val % 11 = 0 :=
  (odd_gcd_cases ⟨x.val, x.val_lt⟩ ho).1 h

theorem odd_mid_val_classes {x : V} (ho : x.val % 2 = 1) (h : 11 ≤ x.val.gcd 330) :
    x.val % 11 = 0 ∨ x.val % 15 = 0 :=
  (odd_gcd_cases ⟨x.val, x.val_lt⟩ ho).2 h

end Mod330

#print axioms Mod330.odd_large_val_eleven
#print axioms Mod330.odd_mid_val_classes
