import Capacity390
import ThreeOutsideClosed
import Affine390
import SevenClass390

namespace Mod390

/-- The remaining normalized extension computation. -/
def FourOutsideCase : Prop :=
  ∀ A : Finset V, A.card = 9 → 0 ∈ A → 3 ∈ A →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) →
    4 ≤ (A.filter fun x => x.val%3 ≠ 0).card → Collision A

/-- The complementary case has no difference of gcd three. -/
def NoThreeCase : Prop :=
  ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) →
    (∀ a ∈ A, ∀ b ∈ A, (b-a).val.gcd 390 ≠ 3) → Collision A

theorem collision_of_gcd_three (four : FourOutsideCase) {A : Finset V} (hc : A.card = 9)
    (hn : ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) {a b : V}
    (ha : a ∈ A) (hb : b ∈ A) (hg : (b-a).val.gcd 390 = 3) : Collision A := by
  classical
  obtain ⟨u, hu⟩ := unit_scale_gcd390 (b-a)
  let e := affineEquiv u a
  let B := A.map e.toEmbedding
  have h0 : 0 ∈ B := Finset.mem_map.mpr ⟨a, ha, by change (u : V) * (a-a) = 0; simp⟩
  have h3 : 3 ∈ B := Finset.mem_map.mpr ⟨b, hb, by
    change (u : V) * (b-a) = 3
    simpa only [hg, Nat.cast_ofNat] using hu⟩
  have hcard : B.card = 9 := (Finset.card_map _).trans hc
  have nonunit : ∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y-x) := by
    intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y',hy',rfl⟩ := Finset.mem_map.mp hy
    change ¬ IsUnit ((u : V)*(y'-a) - (u : V)*(x'-a))
    rw [show (u : V)*(y'-a) - (u : V)*(x'-a) = (u : V)*(y'-x') by ring]
    intro h
    apply hn x' hx' y' hy'
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using (u⁻¹).isUnit.mul h
  apply (collision_affine u a A).mp
  by_contra hf
  have cap := class_le_six B hf 0
  change (B.filter fun x => x.val%3 = 0).card ≤ 6 at cap
  have partition := B.card_filter_add_card_filter_not (fun x => x.val%3 = 0)
  rw [hcard] at partition
  change (B.filter fun x => x.val%3 = 0).card + (B.filter fun x => x.val%3 ≠ 0).card = 9 at partition
  by_cases hfour : 4 ≤ (B.filter fun x => x.val%3 ≠ 0).card
  · exact hf (four B hcard h0 h3 nonunit hfour)
  · have hthree : (B.filter fun x => x.val%3 ≠ 0).card = 3 := by omega
    exact hf (normalized_three_outside hcard h0 h3 hthree)

/-- Combining the two exhaustive cases gives the precise projected-capacity conclusion. -/
theorem capacity_of_cases (four : FourOutsideCase) (other : NoThreeCase) (A : Finset V)
    (hcard : A.card = 9) (h0 : 0 ∈ A) (hgen : AddSubgroup.closure (A : Set V) = ⊤)
    (hn : ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) : OverCapacity A := by
  classical
  apply overCapacity_of_collision
  by_cases ex : ∃ a ∈ A, ∃ b ∈ A, (b-a).val.gcd 390 = 3
  · obtain ⟨a,ha,b,hb,hg⟩ := ex
    exact collision_of_gcd_three four hcard hn ha hb hg
  · exact other A hcard h0 hgen hn (fun a ha b hb hg => ex ⟨a,ha,b,hb,hg⟩)

end Mod390

#print axioms Mod390.collision_of_gcd_three
#print axioms Mod390.capacity_of_cases
