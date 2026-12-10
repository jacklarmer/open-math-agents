import Np390Triple390
import Np390Check390Semantics
import Np390ThirdPoint390

namespace Mod390.Check.Triples

theorem verify_sound {g : ℕ} {b : V} (seed : NoPivot.ThirdSeed g b)
    (closed : verifyTriple g b.val = true) {B : Finset V} (hc : B.card = 9)
    (h0 : 0 ∈ B) (hg : (g : V) ∈ B) (hb : b ∈ B) (hu : InternalUnique B)
    (hp : Nonunit130Pairs B) : False := by
  have bounds : 0 < g ∧ g < 390 ∧ b ∉ Rows.points (base g) ∧
      (insert b (Rows.points (base g))).card + 6 = 9 := by
    rcases seed with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp only [Finset.mem_insert,Finset.mem_singleton] at h <;>
      rcases h with rfl | rfl | rfl <;> decide +kernel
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

end Mod390.Check.Triples

#print axioms Mod390.Check.Triples.verify_sound
