import Basic

namespace Mod330

/-- Multiplication by three identifies the additive group modulo 110 with
the subgroup of multiples of three modulo 330. -/
def sixEmbed : ZMod 110 →+ V where
  toFun x := ((3 * x.val : ℕ) : V)
  map_zero' := by simp
  map_add' x y := by
    change ((3 * (x + y).val : ℕ) : V) = ((3 * x.val : ℕ) : V) + ((3 * y.val : ℕ) : V)
    rw [← Nat.cast_add, ← Nat.mul_add, ZMod.val_add]
    apply ZMod.val_injective 330
    have reduce (n : ℕ) : (3 * n) % 330 = 3 * (n % 110) := Nat.mul_mod_mul_left 3 n 110
    simp only [ZMod.val_natCast, reduce, Nat.mod_mod]

@[simp] theorem sixEmbed_val (x : ZMod 110) : (sixEmbed x).val = 3 * x.val := by
  change (((3 * x.val : ℕ) : V)).val = 3 * x.val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := x.val_lt; omega)]

theorem sixEmbed_injective : Function.Injective sixEmbed := by
  intro x y h
  apply ZMod.val_injective 110
  have h' := congrArg ZMod.val h
  rw [sixEmbed_val, sixEmbed_val] at h'
  omega

theorem mem_sixEmbed_range (y : V) : (∃ x, sixEmbed x = y) ↔ y.val % 3 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    simp
  · intro h
    refine ⟨((y.val / 3 : ℕ) : ZMod 110), ZMod.val_injective 330 ?_⟩
    rw [sixEmbed_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := y.val_lt; omega)]
    omega

@[simp] theorem sixEmbed_one : sixEmbed 1 = (3 : V) := by rfl

#print axioms sixEmbed_injective
#print axioms sixEmbed_val
#print axioms mem_sixEmbed_range
#print axioms sixEmbed_one
end Mod330
