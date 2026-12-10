import Mod130Common
import Mathlib

namespace Mod130

open Finset

/- The affine transport and the unit-times-gcd decomposition are adapted from
the public modulus-330 certificate in jacklarmer/open-math-agents at commit
3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

private def affineEquiv (u : Vˣ) (t : V) : V ≃ V where
  toFun x := (u : V) * (x - t)
  invFun y := (↑u⁻¹ : V) * y + t
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

private theorem affine_unique {A : Finset V} (hU : InternalUnique A) (u : Vˣ) (t : V) :
    InternalUnique (A.map (affineEquiv u t).toEmbedding) := by
  let e := affineEquiv u t
  have restore : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by ext; simp
  intro y hy S hS T hT heq
  have hy' : e.symm y ∈ A := by simpa using (mem_map_of_mem e.symm.toEmbedding hy)
  have pull (X : Finset V) (hX : X ⊆ (A.map e.toEmbedding).erase y) :
      X.map e.symm.toEmbedding ⊆ A.erase (e.symm y) := by
    have h : X.map e.symm.toEmbedding ⊆ ((A.map e.toEmbedding).erase y).map e.symm.toEmbedding :=
      map_subset_map.mpr hX
    simpa only [map_erase, restore, Equiv.coe_toEmbedding] using h
  have eq (X : Finset V) : centeredSum (e.symm y) (X.map e.symm.toEmbedding) =
      (↑u⁻¹ : V) * centeredSum y X := by
    have diff (z : V) : e.symm z - e.symm y = (↑u⁻¹ : V)*(z-y) := by
      change _ * z + t - (_ * y + t) = _
      ring
    simp only [centeredSum, sum_map, Equiv.coe_toEmbedding, diff, mul_sum]
  exact map_inj.mp (hU _ hy' _ (pull _ hS) _ (pull _ hT) (by rw [eq, eq, heq]))

private theorem scale_to_gcd {n : ℕ} [NeZero n] (z : ZMod n) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n)*z = (z.val.gcd n : ZMod n) := by
  have cancel (k : ℕ) : (k % n).gcd n = k.gcd n :=
    Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])
  have preserved (w : (ZMod n)ˣ) (x : ZMod n) :
      ((w : ZMod n)*x).val.gcd n = x.val.gcd n := by
    rw [ZMod.val_mul, cancel]
    exact Nat.Coprime.gcd_mul_left_cancel x.val (ZMod.val_coe_unit_coprime w)
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have h : z.val.gcd n = d := by
    rw [hz, preserved, ZMod.val_natCast, cancel, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [h, hz, ←mul_assoc]
  simp

private def p5 : V →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 130) (ZMod 5)
private def p13 : V →+* ZMod 13 := ZMod.castHom (by decide : 13 ∣ 130) (ZMod 13)

/-- A whole seven-set cannot be confined to a coset of a subgroup with fewer
than 64 elements: at any center its 64 subset sums would all lie in that subgroup. -/
private theorem not_single_coordinate {d : ℕ} (p : V →+* ZMod d) [NeZero d]
    (hsmall : (univ.filter fun z : V => p z = 0).card < 64)
    {A : Finset V} (hA : A.card = 7) (hu : InternalUnique A)
    (a : V) (ha : a ∈ A) : ¬ ∀ x ∈ A, p x = p a := by
  intro same
  have bound := card_le_card_of_injOn (s := (A.erase a).powerset)
    (t := univ.filter fun z : V => p z = 0) (fun S : Finset V => centeredSum a S) (by
      intro S hS
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change p (∑ x ∈ S, (x - a)) = 0
      rw [map_sum]
      apply sum_eq_zero
      intro z hz
      rw [map_sub, same z (mem_erase.mp ((mem_powerset.mp hS) hz)).2, sub_self]) (by
      intro S hS T hT h
      exact hu a ha _ (mem_powerset.mp hS) _ (mem_powerset.mp hT) h)
  rw [card_powerset, card_erase_of_mem ha, hA] at bound
  omega

private theorem small_pair {A : Finset V} (hA : A.card = 7) (hu : InternalUnique A) :
    ∃ a ∈ A, ∃ b ∈ A, (b-a).val.gcd 130 = 1 ∨ (b-a).val.gcd 130 = 2 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have few5 : (univ.filter fun z : V => p5 z = 0).card < 64 := by decide +kernel
  have few13 : (univ.filter fun z : V => p13 z = 0).card < 64 := by decide +kernel
  have some5 := not_single_coordinate p5 few5 hA hu a ha
  have some13 := not_single_coordinate p13 few13 hA hu a ha
  push Not at some5 some13
  obtain ⟨b,hb,hb5⟩ := some5
  obtain ⟨c,hc,hc13⟩ := some13
  have pair {u v : V} (non5 : p5 v ≠ p5 u) (non13 : p13 v ≠ p13 u) :
      (v-u).val.gcd 130 = 1 ∨ (v-u).val.gcd 130 = 2 := by
    have finite : ∀ z : V, p5 z ≠ 0 → p13 z ≠ 0 → z.val.gcd 130 = 1 ∨ z.val.gcd 130 = 2 := by
      decide +kernel
    exact finite _ (by simpa only [map_sub, ne_eq, sub_eq_zero] using non5)
      (by simpa only [map_sub, ne_eq, sub_eq_zero] using non13)
  by_cases hb13 : p13 b = p13 a
  · by_cases hc5 : p5 c = p5 a
    · exact ⟨b,hb,c,hc,pair (by rwa [hc5,ne_comm]) (by rwa [hb13])⟩
    · exact ⟨a,ha,c,hc,pair hc5 hc13⟩
  · exact ⟨a,ha,b,hb,pair hb5 hb13⟩

/-- For seven points it suffices to check two pair types, represented by the
residues `(0,1)` and `(0,2)`. -/
theorem normalize_to_one_or_two {A : Finset V} (hA : A.card = 7) (hu : InternalUnique A) :
    ∃ B : Finset V, B.card = 7 ∧ InternalUnique B ∧ 0 ∈ B ∧ ((1 : V) ∈ B ∨ (2 : V) ∈ B) := by
  obtain ⟨a, ha, b, hb, hg⟩ := small_pair hA hu
  obtain ⟨u, h⟩ := scale_to_gcd (b-a)
  let e := affineEquiv u a
  have hm : (((b-a).val.gcd 130 : ℕ) : V) ∈ A.map e.toEmbedding :=
    mem_map.mpr ⟨b, hb, h⟩
  refine ⟨A.map e.toEmbedding, by simpa using hA, affine_unique hu u a,
    mem_map.mpr ⟨a,ha,by simp [e,affineEquiv]⟩, ?_⟩
  rcases hg with h1 | h2
  · left; simpa [h1] using hm
  · right; simpa [h2] using hm

/-- No two of the points differ by a unit in the residue ring. -/
def NonunitPairs (B : Finset V) : Prop := ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b-a)

private theorem affine_nonunits {B : Finset V} (h : NonunitPairs B) (u : Vˣ) (t : V) :
    NonunitPairs (B.map (affineEquiv u t).toEmbedding) := by
  rintro x hx y hy hunit
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  change IsUnit ((u : V)*(b-t) - (u : V)*(a-t)) at hunit
  rw [show (u : V)*(b-t) - (u : V)*(a-t) = (u : V)*(b-a) by ring] at hunit
  exact h a ha b hb (isUnit_of_mul_isUnit_right hunit)

private theorem missing_units_pair {z : V} (hodd : z.val % 2 = 1) (h0 : ¬IsUnit z)
    (h2 : ¬IsUnit (z-2)) : z = 15 ∨ z = 117 := by
  have classify : ∀ x : V, x.val % 2 = 1 → ¬ x.val.Coprime 130 →
      ¬ (x-2).val.Coprime 130 → x = 15 ∨ x = 117 := by decide +kernel
  apply classify z hodd
  · intro h
    exact h0 (by simpa using (ZMod.isUnit_iff_coprime z.val 130).2 h)
  · intro h
    exact h2 (by simpa using (ZMod.isUnit_iff_coprime (z-2).val 130).2 h)

/-- A mixed-parity seven-set without unit differences normalizes to a fixed
triple. The two admissible odd points with anchors 0,2 are negatives of one
another about the midpoint 1. -/
theorem normalize_to_one_or_triple_of_odd
    (odd_point : ∀ {B : Finset V}, B.card = 7 → InternalUnique B → 0 ∈ B →
      ∃ z ∈ B, z.val % 2 = 1)
    {A : Finset V} (hA : A.card = 7) (hu : InternalUnique A) :
    ∃ B : Finset V, B.card = 7 ∧ InternalUnique B ∧ 0 ∈ B ∧
      ((1 : V) ∈ B ∨ ((2 : V) ∈ B ∧ (15 : V) ∈ B ∧ NonunitPairs B)) := by
  obtain ⟨B,hc,hB,h0,h1|h2⟩ := normalize_to_one_or_two hA hu
  · exact ⟨B,hc,hB,h0,Or.inl h1⟩
  by_cases h : NonunitPairs B
  · obtain ⟨z,hz,ho⟩ := odd_point hc hB h0
    have hz0 : ¬IsUnit z := by simpa only [sub_zero] using h 0 h0 z hz
    obtain hz15|hz117 := missing_units_pair ho hz0 (h 2 h2 z hz)
    · exact ⟨B,hc,hB,h0,Or.inr ⟨h2, hz15 ▸ hz, h⟩⟩
    let e := affineEquiv (-1) 2
    have e0 : e 0 = 2 := by decide +kernel
    have e2 : e 2 = 0 := by decide +kernel
    have e117 : e 117 = 15 := by decide +kernel
    exact ⟨B.map e.toEmbedding, by simpa using hc, affine_unique hB _ _,
      mem_map.mpr ⟨2,h2,e2⟩, Or.inr ⟨mem_map.mpr ⟨0,h0,e0⟩,
        mem_map.mpr ⟨117,hz117 ▸ hz,e117⟩,affine_nonunits h _ _⟩⟩
  · unfold NonunitPairs at h
    push Not at h
    obtain ⟨a,ha,b,hb,w,hw⟩ := h
    let e := affineEquiv w⁻¹ a
    have hit : e b = 1 := by
      change (↑w⁻¹ : V)*(b-a) = 1
      rw [←hw]
      simp
    exact ⟨B.map e.toEmbedding, by simpa using hc, affine_unique hB _ _,
      mem_map.mpr ⟨a,ha,by simp [e,affineEquiv]⟩,Or.inl (mem_map.mpr ⟨b,hb,hit⟩)⟩

end Mod130

#print axioms Mod130.normalize_to_one_or_two
#print axioms Mod130.normalize_to_one_or_triple_of_odd
