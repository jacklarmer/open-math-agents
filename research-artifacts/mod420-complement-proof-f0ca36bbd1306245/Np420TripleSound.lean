import Np420Triple
import Np420CheckSemantics
import TenTriples420

namespace Mod420.Check.Triples

set_option exponentiation.threshold 512 in
theorem verify_sound {g : ℕ} {b : V} (seed : NoPivot.ThirdSeed g b)
    (closed : verifyTriple g b.val = true) {B : Finset V} (hc : B.card = 9)
    (h0 : 0 ∈ B) (hg : (g : V) ∈ B) (hb : b ∈ B) (hu : InternalUnique B)
    (hp : Nonunit140Pairs B) : False := by
  have bounds : 0 < g ∧ g < 420 ∧ b ∉ Rows.points (base g) ∧
      (insert b (Rows.points (base g))).card + 6 = 9 := by
    rcases seed with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨gpos,glt,fresh,size⟩ := bounds
  have baseSub : Rows.points (base g) ⊆ B := by
    rw [Rows.base_points]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hg)
  obtain ⟨rs,hnext,hr,pts⟩ := Rows.next_sound hu (Rows.base_ok gpos glt) baseSub hb fresh
  have eq : rows g b.val = rs := by simp only [rows,hnext,Option.getD_some]
  rw [← eq] at hr pts
  have incl : Rows.points (rows g b.val) ⊆ B := by rw [pts]; exact Finset.insert_subset hb baseSub
  apply covered_excludes hc hu hp 6 (rows g b.val) (pool g b.val) hr incl (by rw [pts]; exact size) _ _ closed
  · unfold pool
    repeat' apply Nat.lt_of_le_of_lt Nat.and_le_left
    decide +kernel
  · intro y hy hf
    have hfor := Pools.forbidden_false (forbidden_clear hu hr incl hy hf)
    have hfull : full.testBit y.val = true :=
      (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true y.val_lt)
    have a0 := adj_hit (hp 0 h0 y hy)
    have ag := adj_hit (hp (g : V) hg y hy)
    have ab := adj_hit (hp b hb y hy)
    simp only [ZMod.val_zero] at a0
    rw [ZMod.val_natCast_of_lt glt] at ag
    simp only [pool, Nat.testBit_and, Nat.testBit_xor, hfull, a0, ag, ab, hfor]
    rfl

end Mod420.Check.Triples

#print axioms Mod420.Check.Triples.verify_sound

namespace Mod420.NoPivot

def TenRootsClosed : Prop :=
    Check.Triples.verifyTriple 5 12 = true ∧
    Check.Triples.verifyTriple 5 26 = true ∧
    Check.Triples.verifyTriple 5 54 = true ∧
    Check.Triples.verifyTriple 5 68 = true ∧
    Check.Triples.verifyTriple 5 82 = true ∧
    Check.Triples.verifyTriple 5 124 = true ∧
    Check.Triples.verifyTriple 15 8 = true ∧
    Check.Triples.verifyTriple 15 22 = true ∧
    Check.Triples.verifyTriple 15 36 = true ∧
    Check.Triples.verifyTriple 15 78 = true

/-- The ten explicit Boolean computations suffice for the whole no-gcd-three branch. -/
theorem collision_of_ten_root_checks (roots : TenRootsClosed) (A : Finset V)
    (size : A.card = 9) (zero : 0 ∈ A) (generates : AddSubgroup.closure (A : Set V) = ⊤)
    (nonunit : ∀ x ∈ A, ∀ y ∈ A, ¬ IsUnit (y-x))
    (noThree : ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 420 ≠ 3) : Collision A := by
  refine collision_of_ten_triples ?_ A size zero generates nonunit noThree
  intro g b seed B card members compatible
  have checked : Check.Triples.verifyTriple g b.val = true := by
    obtain ⟨h5_12, h5_26, h5_54, h5_68, h5_82, h5_124, h15_8, h15_22, h15_36, h15_78⟩ := roots
    rcases seed with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h5_12
      · exact h5_26
      · exact h5_54
      · exact h5_68
      · exact h5_82
      · exact h5_124
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact h15_8
      · exact h15_22
      · exact h15_36
      · exact h15_78
  by_contra unique
  exact Check.Triples.verify_sound seed checked card
    (members (by simp)) (members (by simp)) (members (by simp))
    (internalUnique_iff_noCollision.mpr unique) compatible

end Mod420.NoPivot

#print axioms Mod420.NoPivot.collision_of_ten_root_checks
