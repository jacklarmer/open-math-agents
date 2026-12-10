import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace Mod390

/-- An unoriented difference of size `d` in an additive group. -/
def SignedStep {R : Type*} [AddGroup R] (d h : R) : Prop := h = d ∨ h = -d

/-- A signed triangle forces `d = 0` or `3*d = 0`. The three signed
differences are `y-x`, `z-y`, and `z-x`. -/
theorem signed_triangle_obstruction {R : Type*} [CommRing R] {x y z d : R}
    (hd : d ≠ 0) (h3 : 3*d ≠ 0)
    (hxy : SignedStep d (y-x)) (hyz : SignedStep d (z-y))
    (hxz : SignedStep d (z-x)) : False := by
  rcases hxy with a | a <;> rcases hyz with b | b <;> rcases hxz with c | c
  · exact hd (by linear_combination c - a - b)
  · exact h3 (by linear_combination c - a - b)
  · exact hd (by linear_combination a + b - c)
  · exact hd (by linear_combination c - a - b)
  · exact hd (by linear_combination a + b - c)
  · exact hd (by linear_combination c - a - b)
  · exact h3 (by linear_combination a + b - c)
  · exact hd (by linear_combination a + b - c)

/-- In `Z/130` multiplication by 3 has inverse multiplication by 87. -/
theorem no_monochrome_triple_130 {x y z d : ZMod 130} (hd : d ≠ 0)
    (hxy : SignedStep d (y-x)) (hyz : SignedStep d (z-y))
    (hxz : SignedStep d (z-x)) : False := by
  apply signed_triangle_obstruction hd _ hxy hyz hxz
  intro h
  apply hd
  have inv : (87 : ZMod 130) * 3 = 1 := by decide
  calc
    d = (87 * 3) * d := by rw [inv, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

private theorem no_three_torsion_in_multiples :
    ∀ d : ZMod 390, d ≠ 0 → d.val % 3 = 0 → 3*d ≠ 0 := by decide +kernel

/-- In `Z/390`, a nonzero difference divisible by 3 cannot occur up to
sign on all three edges. This applies to any three points in one coset mod 3. -/
theorem no_monochrome_triple_390 {x y z d : ZMod 390} (hd : d ≠ 0)
    (hd3 : d.val % 3 = 0)
    (hxy : SignedStep d (y-x)) (hyz : SignedStep d (z-y))
    (hxz : SignedStep d (z-x)) : False :=
  signed_triangle_obstruction hd (no_three_torsion_in_multiples d hd hd3) hxy hyz hxz

end Mod390

#print axioms Mod390.signed_triangle_obstruction
#print axioms Mod390.no_monochrome_triple_130
#print axioms Mod390.no_monochrome_triple_390
