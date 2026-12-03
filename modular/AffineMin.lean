import Affine

namespace Mod330

/-- The odd anchor may be chosen with the least gcd among all odd residues
in the translated, scaled set. -/
theorem exists_normalized_bad_min {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      ∃ g ∈ ({3, 5, 11, 15, 33, 55, 165} : Finset ℕ), (g : V) ∈ B ∧
        ∀ x ∈ B, x.val % 2 = 1 → g ≤ x.val.gcd 330 := by
  obtain ⟨t, ht, s₀, hs₀, hop, hcount⟩ := exists_minority_pivot hA
  let other := A.filter fun y => y.val % 2 ≠ t.val % 2
  have hother : other.Nonempty :=
    ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, Ne.symm hop⟩⟩
  obtain ⟨s, hso, hleast⟩ :=
    Finset.exists_min_image other (fun y : V => (y-t).val.gcd 330) hother
  obtain ⟨hs, hpar⟩ := Finset.mem_filter.mp hso
  have hodd : Odd (s-t).val := by
    have hn : (s-t).val % 2 ≠ 0 := fun h =>
      hpar ((unit_center_even_iff 1 s t).mp (by simpa using h))
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := exists_unit_mul_gcd330 (s-t)
  let e := affineEquiv u t
  refine ⟨A.map e.toEmbedding, bad_affine hA u ht, ?_, (s-t).val.gcd 330,
    odd_nonunit_gcd330 hodd (hA.2.2.2.1 t ht s hs), Finset.mem_map.mpr ⟨s, hs, hu⟩, ?_⟩
  · rw [Finset.filter_map, Finset.card_map]
    convert hcount using 1
    congr 1
    ext x
    simp [e, affineEquiv, unit_center_even_iff]
  · intro x hx hoddx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change ((u : V) * (y-t)).val % 2 = 1 at hoddx
    have hyo : y ∈ other := Finset.mem_filter.mpr ⟨hy, fun hp => by
      have hev := (unit_center_even_iff u y t).mpr hp
      omega⟩
    change (s-t).val.gcd 330 ≤ ((u : V) * (y-t)).val.gcd 330
    rw [gcd_val_unit_mul]
    exact hleast y hyo

end Mod330

#print axioms Mod330.exists_normalized_bad_min
