import Capacity390
import Np390NoPivotTransfer

namespace Mod390.NoPivot

theorem compatible_affine (u : Vˣ) (t : V) {B : Finset V} (hB : Compatible B) :
    Compatible (B.map (affineEquiv u t).toEmbedding) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hj
  change ((u:V)*(z-t)-(u:V)*(x-t)).val.gcd 130 ≠ 1
  have eq : (u:V)*(z-t)-(u:V)*(x-t) = (u:V)*(z-x) := by ring
  have reduce (k : ℕ) : (k%390).gcd 130 = k.gcd 130 := Nat.ModEq.gcd_eq
    (show (k%390) ≡ k [MOD 130] by simp only [Nat.ModEq, Nat.mod_mod_of_dvd _ (by decide : 130 ∣ 390)])
  rw [eq, ZMod.val_mul, reduce, Nat.Coprime.gcd_mul_left_cancel _ ((ZMod.val_coe_unit_coprime u).of_dvd_right (by decide : 130 ∣ 390))]
  exact hB x hx z hz

/-- At zero all 256 subset sums would be multiples of 5, in a group with
only 78 such residues. A collision-free nine-set thus has a third point
outside the multiples of 5 when its normalized pivot is 5 or 15. -/
theorem exists_outside_five {B : Finset V} (hc : B.card = 9) (h0 : 0 ∈ B)
    (unique : ¬ Collision B) : ∃ z ∈ B, z.val % 5 ≠ 0 := by
  classical
  by_contra! none
  apply unique
  apply collision_of_overCapacity
  refine ⟨0,h0,5,by decide,by decide,0,by decide,?_⟩
  let f := ZMod.castHom (by decide : 5 ∣ 390) (ZMod 5)
  have castzero (x : V) : f x = 0 ↔ x.val % 5 = 0 := by
    change ZMod.castHom _ (ZMod 5) x = 0 ↔ _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have allsum (S : Finset V) (hS : S ⊆ B.erase 0) : (centeredSum 0 S).val % 5 = 0 := by
    apply (castzero _).mp
    simp only [centeredSum, sub_zero, map_sum]
    apply Finset.sum_eq_zero
    exact fun x hx => (castzero x).mpr (none x (Finset.mem_of_mem_erase (hS hx)))
  have eq : (B.erase 0).powerset.filter (fun S => (centeredSum 0 S).val % 5 = 0) =
      (B.erase 0).powerset := by
    apply Finset.filter_true_of_mem
    exact fun S hS => allsum S (Finset.mem_powerset.mp hS)
  rw [eq, Finset.card_powerset, Finset.card_erase_of_mem h0, hc]
  decide

end Mod390.NoPivot

#print axioms Mod390.NoPivot.exists_outside_five
