import Base462
import Mathlib.Data.ZMod.Units

namespace Mod462

/- The affine transport and unit normalization adapt the public modulus-330 certificate
at jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90. -/

def affineEquiv (u : Vˣ) (t : V) : V ≃ V where
  toFun x := (u : V) * (x - t)
  invFun y := (↑u⁻¹ : V) * y + t
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

private theorem collision_map_of_difference (e : V ≃ V) (m : V)
    (he : ∀ x a, e x - e a = m * (x-a)) {A : Finset V} (h : Collision A) :
    Collision (A.map e.toEmbedding) := by
  obtain ⟨a,ha,S,hS,T,hT,hne,hs⟩ := h
  have center (X : Finset V) :
      centeredSum (e a) (X.map e.toEmbedding) = m * centeredSum a X := by
    simp only [centeredSum, Finset.sum_map, Equiv.coe_toEmbedding, he, Finset.mul_sum]
  refine ⟨e a, Finset.mem_map_of_mem _ ha, S.map e.toEmbedding, ?_,
    T.map e.toEmbedding, ?_, fun eq => hne (Finset.map_inj.mp eq), ?_⟩
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hS : S.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hT : T.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · rw [center, center, hs]

theorem collision_affine (u : Vˣ) (t : V) (A : Finset V) :
    Collision (A.map (affineEquiv u t).toEmbedding) ↔ Collision A := by
  let e := affineEquiv u t
  constructor
  · intro h
    have he (x a : V) : e.symm x - e.symm a = (↑u⁻¹ : V) * (x-a) := by
      change _ * x + t - (_ * a + t) = _; ring
    have back := collision_map_of_difference e.symm _ he h
    have restore : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
      ext x
      simp
    rwa [restore] at back
  · apply collision_map_of_difference e (u : V)
    intro x a
    change _ * (x-t) - _ * (a-t) = _; ring

private theorem gcd_of_val_mod (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

private theorem gcd_preserved (u : Vˣ) (z : V) : ((u : V)*z).val.gcd 462 = z.val.gcd 462 := by
  rw [ZMod.val_mul, gcd_of_val_mod]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

theorem unit_scale_gcd462 (z : V) : ∃ u : Vˣ, (u : V)*z = (z.val.gcd 462 : V) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd 462 = d := by
    rw [hz, gcd_preserved, ZMod.val_natCast, gcd_of_val_mod, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

end Mod462

#print axioms Mod462.collision_affine
#print axioms Mod462.unit_scale_gcd462
