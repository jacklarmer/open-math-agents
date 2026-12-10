import ThreeOutsideKernel
import Affine390

namespace Mod390

private def toThree : V →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 390) (ZMod 3)

private theorem toThree_val (x : V) : (toThree x).val = x.val % 3 := by
  rw [toThree, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]

/-- Recentring at `a` sends its class modulo 3 exactly to the multiples of
three, even when the affine map interchanges the two other classes. -/
theorem affine_zero_class_iff (u : Vˣ) (a x : V) :
    (affineEquiv u a x).val % 3 = 0 ↔ x.val % 3 = a.val % 3 := by
  change ((u : V) * (x-a)).val % 3 = 0 ↔ _
  rw [← toThree_val, ← toThree_val, ← toThree_val, map_mul, map_sub]
  change _ = (0 : ZMod 3).val ↔ _
  rw [(ZMod.val_injective 3).eq_iff, (ZMod.val_injective 3).eq_iff,
    (u.isUnit.map toThree).mul_right_eq_zero, sub_eq_zero]

/-- If a class mod 3 contains six of the nine points and a pair whose
difference has gcd exactly 3 with 390, the normalized branch applies. -/
theorem six_in_class_of_checked (hc : Mod130.Except.verify = true) {A : Finset V}
    (hcard : A.card = 9) {a b : V} (ha : a ∈ A) (hb : b ∈ A)
    (hgcd : (b-a).val.gcd 390 = 3) (hclass : (A.filter fun x => x.val%3 = a.val%3).card = 6) :
    Collision A := by
  obtain ⟨u, hscale⟩ := unit_scale_gcd390 (b-a)
  let e := affineEquiv u a
  have hzero : 0 ∈ A.map e.toEmbedding :=
    Finset.mem_map.mpr ⟨a, ha, by change (u : V) * (a-a) = 0; simp⟩
  have hthree : 3 ∈ A.map e.toEmbedding :=
    Finset.mem_map.mpr ⟨b, hb, by change (u : V) * (b-a) = 3; simpa only [hgcd, Nat.cast_ofNat] using hscale⟩
  have six : ((A.map e.toEmbedding).filter fun x => x.val%3 = 0).card = 6 := by
    rw [Finset.filter_map, Finset.card_map]
    exact (congrArg Finset.card (Finset.filter_congr (fun x _ => affine_zero_class_iff u a x))).trans hclass
  have total := (A.map e.toEmbedding).card_filter_add_card_filter_not (fun y => y.val%3 = 0)
  rw [six, Finset.card_map, hcard] at total
  apply (collision_affine u a A).mp
  apply three_outside_of_checked hc (by simpa using hcard) hzero hthree
  exact Nat.add_left_cancel (show 6 + _ = 6 + 3 from total)

end Mod390

#print axioms Mod390.affine_zero_class_iff
#print axioms Mod390.six_in_class_of_checked
