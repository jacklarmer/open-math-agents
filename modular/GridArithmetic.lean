import Basic

namespace Mod330

/-- Reading a difference modulo a divisor of 330 tests equality of the two coordinates. -/
theorem grid_sub_mod_iff (x y : V) {d : ℕ} [NeZero d] (hd : d ∣ 330) :
    (y-x).val % d = 0 ↔ x.val % d = y.val % d := by
  let f := ZMod.castHom hd (ZMod d)
  have v (a : V) : (f a).val = a.val % d := by
    dsimp only [f]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  rw [← v, ← v, ← v, map_sub]
  rw [← ZMod.val_zero (n := d)]
  rw [(ZMod.val_injective d).eq_iff, (ZMod.val_injective d).eq_iff, sub_eq_zero, eq_comm]

private theorem odd_gcd_5_or_11 : ∀ k : Fin 330, k.val % 2 = 1 →
    5 ≤ k.val.gcd 330 → k.val % 5 = 0 ∨ k.val % 11 = 0 := by
  decide +kernel

/-- Opposite parity and a gcd of at least five force agreement in one grid coordinate. -/
theorem grid_cross_agree (x y : V) (hpar : x.val % 2 ≠ y.val % 2)
    (hmin : 5 ≤ (y-x).val.gcd 330) :
    x.val % 5 = y.val % 5 ∨ x.val % 11 = y.val % 11 := by
  have hodd : (y-x).val % 2 ≠ 0 := fun h => hpar ((grid_sub_mod_iff x y (by decide)).mp h)
  exact (odd_gcd_5_or_11 ⟨_, (y-x).val_lt⟩ (by change (y-x).val % 2 = 1; omega) hmin).imp
    (grid_sub_mod_iff x y (by decide)).mp (grid_sub_mod_iff x y (by decide)).mp

/-- One common grid cell fixes the residue modulo 55. -/
theorem grid_same_55 (x y : V) (h5 : x.val % 5 = y.val % 5)
    (h11 : x.val % 11 = y.val % 11) : x.val % 55 = y.val % 55 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 11)).mp ⟨h5, h11⟩

/-- Adding agreement of parity fixes the residue modulo 110. -/
theorem grid_same_110 (x y : V) (h2 : x.val % 2 = y.val % 2)
    (h5 : x.val % 5 = y.val % 5) (h11 : x.val % 11 = y.val % 11) :
    x.val % 110 = y.val % 110 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 55)).mp
    ⟨h2, grid_same_55 x y h5 h11⟩

end Mod330

#print axioms Mod330.grid_sub_mod_iff
#print axioms Mod330.grid_cross_agree
#print axioms Mod330.grid_same_55
#print axioms Mod330.grid_same_110
