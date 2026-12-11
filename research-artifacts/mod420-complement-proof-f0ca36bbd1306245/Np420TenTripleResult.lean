import Np420TripleSound
import TenTriples420
import Np420TripleClosed

namespace Mod420.NoPivot

theorem checked_third_seed {g : ℕ} {b : V} (seed : ThirdSeed g b) :
    Check.Triples.verifyTriple g b.val = true := by
  rcases seed with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Check.Triples.Numeric.closed5_12
    · exact Check.Triples.Numeric.closed5_26
    · exact Check.Triples.Numeric.closed5_54
    · exact Check.Triples.Numeric.closed5_68
    · exact Check.Triples.Numeric.closed5_82
    · exact Check.Triples.Numeric.closed5_124
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact Check.Triples.Numeric.closed15_8
    · exact Check.Triples.Numeric.closed15_22
    · exact Check.Triples.Numeric.closed15_36
    · exact Check.Triples.Numeric.closed15_78

/-- Every one of the ten normalized seeds forces a collision. -/
theorem normalized_collision (g : ℕ) (b : V) (seed : ThirdSeed g b) (B : Finset V)
    (size : B.card = 9) (members : ({0,(g : V),b} : Finset V) ⊆ B)
    (hp : Compatible B) : Collision B := by
  by_contra unique
  exact Check.Triples.verify_sound seed (checked_third_seed seed) size
    (members (by simp)) (members (by simp)) (members (by simp))
    (internalUnique_iff_noCollision.mpr unique) hp

/-- The ten checked roots cover every generating nine-set through zero whose
pair differences are nonunits modulo 140. -/
theorem collision_of_nonunit140_pairs_via_triples (A : Finset V) (hc : A.card = 9) (h0 : 0 ∈ A)
    (gen : AddSubgroup.closure (A : Set V) = ⊤) (hp : Nonunit140Pairs A) : Collision A := by
  obtain ⟨u,t,g,b,seed,sub⟩ := exists_affine_third_seed A h0 gen hp
  exact (collision_affine u t A).mp (normalized_collision g b seed _ (by simpa using hc) sub
    (compatible_affine u t hp))

/-- The same conclusion in the hypotheses of the zero-gcd-three branch. -/
theorem collision_without_three (A : Finset V) (hc : A.card = 9) (h0 : 0 ∈ A)
    (gen : AddSubgroup.closure (A : Set V) = ⊤)
    (nonunit : ∀ x ∈ A, ∀ y ∈ A, ¬IsUnit (y-x))
    (noThree : ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 420 ≠ 3) : Collision A :=
  collision_of_ten_triples normalized_collision A hc h0 gen nonunit noThree

end Mod420.NoPivot

#print axioms Mod420.NoPivot.normalized_collision
#print axioms Mod420.NoPivot.collision_of_nonunit140_pairs_via_triples
#print axioms Mod420.NoPivot.collision_without_three
