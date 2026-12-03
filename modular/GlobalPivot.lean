import AffineMin

namespace Mod330

/-- A lower bound for the gcd of every difference from an even to an odd point. -/
def CrossGcdMin (A : Finset V) (g : ℕ) : Prop :=
  ∀ x ∈ A, x.val % 2 = 0 → ∀ y ∈ A, y.val % 2 = 1 → g ≤ (y-x).val.gcd 330

theorem CrossGcdMin.at_zero {A : Finset V} {g : ℕ} (h : CrossGcdMin A g) (h0 : 0 ∈ A)
    {y : V} (hy : y ∈ A) (ho : y.val % 2 = 1) : g ≤ y.val.gcd 330 := by
  simpa using h 0 h0 (by decide) y hy ho

private theorem affine_same_parity_count (A : Finset V) (u : Vˣ) (t : V) :
    ((A.map (affineEquiv u t).toEmbedding).filter fun x => x.val % 2 = 0).card =
      (A.filter fun x => x.val % 2 = t.val % 2).card := by
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
  exact and_congr_right fun _ => unit_center_even_iff u x t

private theorem affine_cross_from_pivot {A : Finset V} {g : ℕ} (u : Vˣ) (t : V)
    (least : ∀ x ∈ A, x.val % 2 = t.val % 2 →
      ∀ y ∈ A, y.val % 2 ≠ t.val % 2 → g ≤ (y-x).val.gcd 330) :
    CrossGcdMin (A.map (affineEquiv u t).toEmbedding) g := by
  intro a ha hea b hb hob
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  change ((u : V) * (x-t)).val % 2 = 0 at hea
  change ((u : V) * (y-t)).val % 2 = 1 at hob
  have hxp := (unit_center_even_iff u x t).mp hea
  have hyp : y.val % 2 ≠ t.val % 2 := fun h => by
    have := (unit_center_even_iff u y t).mpr h
    omega
  change g ≤ ((u : V) * (y-t) - u * (x-t)).val.gcd 330
  rw [show (u : V) * (y-t) - u * (x-t) = u * (y-x) by ring, gcd_val_unit_mul]
  exact least x hx hxp y hy hyp

/-- Centering at any even residue and scaling by any unit preserve the bound. -/
theorem crossGcdMin_recenter {B : Finset V} {g : ℕ} (h : CrossGcdMin B g)
    (u : Vˣ) {t : V} (ht : t.val % 2 = 0) :
    CrossGcdMin (B.map (affineEquiv u t).toEmbedding) g := by
  apply affine_cross_from_pivot
  intro x hx he y hy ho
  rw [ht] at he ho
  exact h x hx he y hy (by omega)

/-- Any even pivot whose selected opposite point maps to the same anchor gives
another normalized candidate with the original all-pairs bound. -/
theorem normalized_recenter_even {B : Finset V} {g : ℕ} {s t : V} {u : Vˣ}
    (hB : Bad B) (heven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : CrossGcdMin B g) (ht : t ∈ B) (htEven : t.val % 2 = 0)
    (hs : s ∈ B) (hu : (u : V) * (s-t) = (g : V)) :
    let B' := B.map (affineEquiv u t).toEmbedding
    Bad B' ∧ (B'.filter fun x => x.val % 2 = 0).card ≤ 4 ∧ (g : V) ∈ B' ∧
      CrossGcdMin B' g := by
  dsimp only
  refine ⟨bad_affine hB u ht, ?_, Finset.mem_map.mpr ⟨s, hs, hu⟩,
    crossGcdMin_recenter hmin u htEven⟩
  rwa [affine_same_parity_count, htEven]

/-- A single choice of normalization puts a globally least opposite-parity
difference at `g`, counting every pivot in the smaller parity class. -/
theorem exists_normalized_bad_global_min {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      ∃ g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ), (g : V) ∈ B ∧
        CrossGcdMin B g := by
  obtain ⟨p, hp, q, hq, hop, hsmall⟩ := exists_minority_pivot hA
  let small := A.filter fun x => x.val % 2 = p.val % 2
  let other := A.filter fun y => y.val % 2 ≠ p.val % 2
  let pairs := small ×ˢ other
  have hne : pairs.Nonempty := ⟨(p,q), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨hp, rfl⟩, Finset.mem_filter.mpr ⟨hq, hop.symm⟩⟩⟩
  obtain ⟨⟨t,s⟩, hpair, hleast⟩ :=
    Finset.exists_min_image pairs (fun z : V × V => (z.2-z.1).val.gcd 330) hne
  obtain ⟨htSmall, hsOther⟩ := Finset.mem_product.mp hpair
  obtain ⟨ht, htp⟩ := Finset.mem_filter.mp htSmall
  obtain ⟨hs, hsp⟩ := Finset.mem_filter.mp hsOther
  have hodd : Odd (s-t).val := by
    have hneven : (s-t).val % 2 ≠ 0 := fun he => by
      have hst := (unit_center_even_iff 1 s t).mp (by simpa using he)
      exact hsp (hst.trans htp)
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := exists_unit_mul_gcd330 (s-t)
  refine ⟨A.map (affineEquiv u t).toEmbedding, bad_affine hA u ht, ?_, (s-t).val.gcd 330,
    odd_nonunit_gcd330 hodd (hA.2.2.2.1 t ht s hs), Finset.mem_map.mpr ⟨s, hs, hu⟩, ?_⟩
  · rwa [affine_same_parity_count, htp]
  · apply affine_cross_from_pivot
    intro x hx hxp y hy hyp
    apply hleast (x,y)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hxp.trans htp⟩,
      Finset.mem_filter.mpr ⟨hy, fun h => hyp (h.trans htp.symm)⟩⟩

end Mod330

#print axioms Mod330.exists_normalized_bad_global_min
#print axioms Mod330.normalized_recenter_even
#print axioms Mod330.crossGcdMin_recenter
#print axioms Mod330.CrossGcdMin.at_zero
