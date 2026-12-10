import Np390NoPivotTransfer

namespace Mod390.NoPivot

/-- The three possible representatives for the third residue after the pivot is fixed. -/
def ThirdSeed (g : ℕ) (b : V) : Prop :=
  (g = 5 ∧ b ∈ ({96, 226, 356} : Finset V)) ∨
  (g = 15 ∧ b ∈ ({106, 236, 366} : Finset V))

private def pivotUnit (i : Fin 4) : Vˣ :=
  match i with
  | 0 => 1
  | 1 => ZMod.unitOfCoprime 79 (by decide)
  | 2 => ZMod.unitOfCoprime 157 (by decide)
  | 3 => ZMod.unitOfCoprime 313 (by decide)

private theorem pivotUnit_fix {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ)) (i : Fin 4) :
    (pivotUnit i : V) * (g : V) = (g : V) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> fin_cases i <;> decide

private theorem third_orbit {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ)) :
    ∀ z : V, z.val % 5 ≠ 0 → z.val.gcd 130 ≠ 1 → (z - (g : V)).val.gcd 130 ≠ 1 →
      ∃ i : Fin 4, ThirdSeed g ((pivotUnit i : V) * z) ∨
        ThirdSeed g ((pivotUnit i : V) * ((g : V) - z)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> unfold ThirdSeed <;> decide +kernel

/-- Multiplication by a unit fixes the normalized pivot. Composing with reflection
in the midpoint exchanges the two pivot residues and gives the other orientation. -/
theorem normalize_third_point {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ))
    {B : Finset V} (h0 : 0 ∈ B) (hp : (g : V) ∈ B) (compatible : Compatible B)
    {z : V} (hz : z ∈ B) (h5 : z.val % 5 ≠ 0) :
    ∃ (u : Vˣ) (t b : V), ThirdSeed g b ∧
      0 ∈ B.map (affineEquiv u t).toEmbedding ∧
      (g : V) ∈ B.map (affineEquiv u t).toEmbedding ∧
      b ∈ B.map (affineEquiv u t).toEmbedding := by
  have hc : z.val.gcd 130 ≠ 1 := by simpa using compatible 0 h0 z hz
  obtain ⟨i, hi | hi⟩ := third_orbit hg z h5 hc (compatible _ hp z hz)
  · let u := pivotUnit i
    refine ⟨u, 0, (u : V) * z, hi, ?_, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨0, h0, by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨g, hp, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
    · exact Finset.mem_map.mpr ⟨z, hz, by simp [affineEquiv]⟩
  · let u := pivotUnit i
    refine ⟨-u, g, (u : V) * ((g : V) - z), hi, ?_, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨g, hp, by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨0, h0, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
    · refine Finset.mem_map.mpr ⟨z, hz, ?_⟩
      change (-u : Vˣ).val * (z - (g : V)) = (u : V) * ((g : V) - z)
      rw [Units.val_neg]
      ring

end Mod390.NoPivot

#print axioms Mod390.NoPivot.normalize_third_point
