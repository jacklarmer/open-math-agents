import Generation
import Minority
import NormalizeUnit

namespace Mod330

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

theorem affine_collision_iff (u : Vˣ) (t : V) (A : Finset V) :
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

theorem bad_affine {A : Finset V} (hA : Bad A) (u : Vˣ) {t : V} (ht : t ∈ A) :
    Bad (A.map (affineEquiv u t).toEmbedding) := by
  obtain ⟨hcard, hzero, hgen, hnon, hdis⟩ := hA
  let e := affineEquiv u t
  refine ⟨by rwa [Finset.card_map], ?_, ?_, ?_, fun h => hdis ((affine_collision_iff u t A).mp h)⟩
  · exact Finset.mem_map.mpr ⟨t, ht, by simp [affineEquiv]⟩
  · have same : A.map (affineEquiv u t).toEmbedding =
        A.image (fun x : V => (u : V) * (x-t)) := by
      ext z
      rw [Finset.mem_map, Finset.mem_image]
      constructor <;> rintro ⟨x, hx, eq⟩ <;> exact ⟨x, hx, eq⟩
    rw [same]
    exact affine_generation A u t hzero hgen
  · intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    change IsUnit ((u : V) * (y-t) - u * (x-t)) at hab
    rw [show (u : V) * (y-t) - u * (x-t) = u*(y-x) by ring] at hab
    exact hnon x hx y hy (isUnit_of_mul_isUnit_right hab)

theorem exists_normalized_bad {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      ∃ g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ), (g : V) ∈ B := by
  obtain ⟨t, ht, s, hs, hpar, hmin⟩ := exists_minority_pivot hA
  have hodd : Odd (s-t).val := by
    have hn : (s-t).val % 2 ≠ 0 := by
      intro h
      exact hpar ((unit_center_even_iff 1 s t).mp (by simpa using h)).symm
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := exists_unit_mul_gcd330 (s-t)
  let e := affineEquiv u t
  refine ⟨A.map e.toEmbedding, bad_affine hA u ht, ?_, (s-t).val.gcd 330,
    odd_nonunit_gcd330 hodd (hA.2.2.2.1 t ht s hs), ?_⟩
  · rw [Finset.filter_map, Finset.card_map]
    convert hmin using 1
    congr 1
    ext x
    simp [e, affineEquiv, unit_center_even_iff]
  · exact Finset.mem_map.mpr ⟨s, hs, hu⟩

end Mod330

#print axioms Mod330.affine_collision_iff
#print axioms Mod330.bad_affine
#print axioms Mod330.exists_normalized_bad
