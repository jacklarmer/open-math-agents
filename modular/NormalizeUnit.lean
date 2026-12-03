import Mathlib

namespace Mod330

private lemma gcd_mod_value (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

/-- The gcd stratum of a residue is invariant under every unit. -/
theorem gcd_val_unit_mul {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (z : ZMod n) :
    ((u : ZMod n) * z).val.gcd n = z.val.gcd n := by
  rw [ZMod.val_mul, gcd_mod_value]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

/-- Mathlib's unit-times-divisor decomposition has a unique divisor: the gcd. -/
theorem exists_unit_mul_gcd {n : ℕ} [NeZero n] (z : ZMod n) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n) * z = (z.val.gcd n : ZMod n) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd n = d := by
    rw [hz, gcd_val_unit_mul, ZMod.val_natCast, gcd_mod_value, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

theorem exists_unit_mul_gcd330 (z : ZMod 330) :
    ∃ u : (ZMod 330)ˣ, (u : ZMod 330) * z = (z.val.gcd 330 : ZMod 330) :=
  exists_unit_mul_gcd z

theorem odd_nonunit_gcd330 {z : ZMod 330} (hodd : Odd z.val) (hunit : ¬ IsUnit z) :
    z.val.gcd 330 ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ) := by
  have hd := Nat.gcd_dvd_right z.val 330
  have ho := Odd.of_dvd_nat hodd (Nat.gcd_dvd_left z.val 330)
  have hn : z.val.gcd 330 ≠ 1 := by
    intro h
    apply hunit
    simpa using (ZMod.isUnit_iff_coprime z.val 330).2 h
  have cases' : ∀ k : Fin 331, k.val ∣ 330 → k.val % 2 = 1 → k.val ≠ 1 →
      k.val ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ) := by decide +kernel
  exact cases' ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (Nat.odd_iff.mp ho) hn

end Mod330

#print axioms Mod330.gcd_val_unit_mul
#print axioms Mod330.exists_unit_mul_gcd330
#print axioms Mod330.odd_nonunit_gcd330
