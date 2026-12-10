import Np390Triple390Sound
import Np390TripleTransfer390
import Np390TripleClosed

namespace Mod390.NoPivot

theorem checked_third_seed {g : ℕ} {b : V} (seed : ThirdSeed g b) :
    Check.Triples.verifyTriple g b.val = true := by
  rcases seed with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;>
    simp only [Finset.mem_insert,Finset.mem_singleton] at h <;> rcases h with rfl | rfl | rfl
  · exact Check.Triples.Numeric.closed5_96
  · exact Check.Triples.Numeric.closed5_226
  · exact Check.Triples.Numeric.closed5_356
  · exact Check.Triples.Numeric.closed15_106
  · exact Check.Triples.Numeric.closed15_236
  · exact Check.Triples.Numeric.closed15_366

/-- A second kernel certificate for the generating nonunit-difference branch,
with six preassigned triples and shorter finite searches. -/
theorem collision_of_nonunit130_pairs_via_triples (A : Finset V) (hc : A.card = 9) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (hp : Nonunit130Pairs A) : Collision A := by
  apply collision_of_six_triples _ A hc h0 hg hp
  intro g b seed B size zero pivot third compatible
  by_contra unique
  exact Check.Triples.verify_sound seed (checked_third_seed seed) size zero pivot third
    (internalUnique_iff_noCollision.mpr unique) compatible

end Mod390.NoPivot

#print axioms Mod390.NoPivot.collision_of_nonunit130_pairs_via_triples
