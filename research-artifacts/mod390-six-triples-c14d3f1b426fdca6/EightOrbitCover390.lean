import ThirdPoint390
import PivotEscape390
import EightPivot390

namespace Mod390.NoPivot

private theorem has_nonmultiple_five (B : Finset V)
    (generates : AddSubgroup.closure (B : Set V) = ⊤) :
    ∃ x ∈ B, x.val % 5 ≠ 0 := by
  let f := ZMod.castHom (by decide : 5 ∣ 390) (ZMod 5)
  by_contra! all_zero
  have in_kernel : AddSubgroup.closure (B : Set V) ≤ f.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change ZMod.castHom (by decide : 5 ∣ 390) (ZMod 5) x = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]
    exact all_zero x hx
  rw [generates] at in_kernel
  have one := in_kernel (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
  change f 1 = 0 at one
  exact (by decide : (1 : ZMod 5) ≠ 0) (by simpa using one)

private theorem affine_map_twice (A : Finset V) (u v : Vˣ) (t s : V) :
    (A.map (affineEquiv u t).toEmbedding).map (affineEquiv v s).toEmbedding =
      A.map (affineEquiv (v * u) (t + (↑u⁻¹ : V) * s)).toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext x
  change (v : V) * ((u : V) * (x - t) - s) =
    ((v : V) * (u : V)) * (x - (t + (↑u⁻¹ : V) * s))
  have inv_mul : (u : V) * (↑u⁻¹ : V) = 1 := u.mul_inv
  calc
    _ = (v : V) * ((u : V) * (x - t) - 1 * s) := by rw [one_mul]
    _ = _ := by rw [← inv_mul]; ring

/-- Any generating, zero-containing compatible set is affinely equivalent to a set
containing one of the six designated triples. Its size and collision behavior are arbitrary. -/
theorem exists_affine_third_seed (A : Finset V) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (hA : Compatible A) :
    ∃ (u : Vˣ) (t : V) (g : ℕ) (b : V), ThirdSeed g b ∧
      ({0, (g : V), b} : Finset V) ⊆ A.map (affineEquiv u t).toEmbedding := by
  obtain ⟨u,t,g,hp,hzero,hpivot,hcomp,hgen⟩ := normalized_two_pivot A h0 hg hA
  obtain ⟨z,hz,h5⟩ := has_nonmultiple_five _ hgen
  obtain ⟨v,s,b,hseed,hz',hg',hb'⟩ := normalize_third_point hp hzero hpivot hcomp hz h5
  refine ⟨v * u, t + (↑u⁻¹ : V) * s, g, b, hseed, ?_⟩
  rw [← affine_map_twice A u v t s]
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro hz' (And.intro hg' hb')

/-- The six normalized triples cover every collision-free eight-point set in the
generating compatible branch, preserving its cardinality, compatibility, and generation. -/
theorem eight_orbit_cover (A : Finset V) (hc : A.card = 8) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (hA : Compatible A) (hn : ¬ Collision A) :
    ∃ (u : Vˣ) (t : V) (g : ℕ) (b : V), let B := A.map (affineEquiv u t).toEmbedding
      ThirdSeed g b ∧ ({0, (g : V), b} : Finset V) ⊆ B ∧ B.card = 8 ∧
      Compatible B ∧ ¬ Collision B ∧ AddSubgroup.closure (B : Set V) = ⊤ := by
  obtain ⟨u,t,g,b,hseed,hsub⟩ := exists_affine_third_seed A h0 hg hA
  exact ⟨u,t,g,b,hseed,hsub,by simpa using hc,compatible_affine u t hA,
    fun h => hn ((collision_affine u t A).mp h),generating_affine h0 hg u t⟩

end Mod390.NoPivot

#print axioms Mod390.NoPivot.exists_affine_third_seed
#print axioms Mod390.NoPivot.eight_orbit_cover
