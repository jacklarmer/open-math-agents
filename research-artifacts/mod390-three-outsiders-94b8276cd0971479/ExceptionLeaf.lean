import ExceptionCheck
import Check130Semantics

namespace Mod130.Except

private theorem zero_bit_of_rows {rs : List Check.Row} (f : Check.Row → ℕ) (i : ℕ)
    (h : ∀ r ∈ rs, (f r).testBit i = false) :
    (rs.foldl (fun m r => m ||| f r) 0).testBit i = false := by
  apply List.foldlRecOn (motive := fun m : ℕ => m.testBit i = false)
  · simp
  · intro m hm r hr
    simp only [Nat.testBit_or, hm, h r hr, Bool.false_or]

private theorem full_on (z : V) : Check.full.testBit z.val = true :=
  (Nat.testBit_two_pow_sub_one 130 z.val).trans (decide_eq_true z.val_lt)

private theorem union_bound {rs : List Check.Row} (hr : Rows.OK rs) : unionRows rs < 2^130 := by
  unfold unionRows
  apply List.foldlRecOn (motive := fun m : ℕ => m < 2^130)
  · decide
  · intro m hm r h
    exact Nat.or_lt_two_pow hm (hr.2 r h).2.1

/-- A passing exceptional leaf omits at most one pair of opposite differences,
and the union of all the rows translated by twice their individual centers is full. -/
theorem leaf_sound {rs : List Check.Row} {B : Finset V} (hr : Rows.OK rs)
    (heq : Rows.points rs = B) (hcheck : leaf rs = true) (hnf : unionRows rs ≠ Check.full) :
    ∃ g : V,
      (∀ d : V, (∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d) → d = g ∨ d = -g) ∧
      (∀ z : V, ∃ a ∈ B, Differences.Difference a (B.erase a) (z-2*a)) := by
  subst B
  let m := (Check.full ^^^ unionRows rs).log2
  change ((unionRows rs == Check.full) ||
    (((unionRows rs ||| (1 <<< m) ||| (1 <<< (130-m))) == Check.full) &&
      (shiftedRows rs == Check.full))) = true at hcheck
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hnf, false_or] at hcheck
  have hm : m < 130 := by
    by_cases hz : (Check.full ^^^ unionRows rs) = 0
    · simp [m, hz]
    · exact (Nat.log2_lt hz).mpr (Nat.xor_lt_two_pow (by decide : Check.full < 2^130) (union_bound hr))
  refine ⟨(m : V), ?_, ?_⟩
  · intro d hmissing
    have hbit : (unionRows rs).testBit d.val = false := by
      apply zero_bit_of_rows Prod.snd
      intro r h
      exact Bool.eq_false_iff.mpr fun hb =>
        hmissing (r.1 : V) (Rows.row_mem h) (((hr.2 r h).2.2 d).mp hb)
    have holes := congrArg (fun n : ℕ => n.testBit d.val) hcheck.1
    change (unionRows rs ||| (1 <<< m) ||| (1 <<< (130-m))).testBit d.val = _ at holes
    rw [full_on] at holes
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, hbit, Bool.false_or,
      Bool.or_eq_true, decide_eq_true_eq] at holes
    rcases holes with h | h
    · left
      apply ZMod.val_injective
      rw [ZMod.val_natCast_of_lt hm]
      omega
    · right
      calc d = (d.val : V) := (ZMod.natCast_zmod_val d).symm
           _ = ((130-m : ℕ) : V) := congrArg (fun n : ℕ => (n : V)) h.symm
           _ = -(m : V) := by rw [Nat.cast_sub (by omega),show ((130:ℕ) : V)=0 by decide,zero_sub]
  · intro z
    have hbit : (shiftedRows rs).testBit z.val = true := by rw [hcheck.2, full_on]
    by_contra! hmiss
    have clear : (shiftedRows rs).testBit z.val = false := by
      apply zero_bit_of_rows (fun r => Check.rot r.2 ((2*r.1)%130))
      intro r h
      let a : V := r.1
      have spec := (hr.2 r h).2
      have value : (2*a).val = (2*r.1)%130 := by
        rw [show 2*a = ((2*r.1 : ℕ) : V) by simp [a], ZMod.val_natCast]
      change (Bits.rot r.2 ((2*r.1)%130)).testBit z.val = false
      rw [← value, Differences.testBit_rot _ spec.1]
      exact Bool.eq_false_iff.mpr fun hb => hmiss a (Rows.row_mem h) ((spec.2 _).mp hb)
    simp_all

#print axioms leaf_sound

end Mod130.Except
