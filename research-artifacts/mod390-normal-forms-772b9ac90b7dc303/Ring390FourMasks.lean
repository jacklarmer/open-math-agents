import Ring390Four
import Check390Diff

namespace Ring390.Four

set_option exponentiation.threshold 512

/-- Points are ordered by class first and by their least representative second. -/
def orderKey (x : V) : Nat := if x.val % 3 ≠ 0 then x.val else x.val + 390

private theorem outside_table :
    ∀ i : Fin 390, outsideMask.testBit i.val = decide (i.val % 3 ≠ 0) := by
  decide +kernel

private theorem nonunit_table :
    ∀ i : Fin 390, nonunitMask.testBit i.val = decide (¬ i.val.Coprime 390) := by
  decide +kernel

theorem outside_hit {x : V} (hx : x.val % 3 ≠ 0) :
    outsideMask.testBit x.val = true := by
  exact (outside_table ⟨x.val, x.val_lt⟩).trans (decide_eq_true hx)

theorem nonunit_hit {x : V} (hx : ¬ IsUnit x) : nonunitMask.testBit x.val = true := by
  apply (nonunit_table ⟨x.val, x.val_lt⟩).trans
  apply decide_eq_true
  intro hc
  apply hx
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 390).mpr hc

theorem rot_nonunit_hit {a x : V} (hx : ¬ IsUnit (x-a)) :
    (Check.rot nonunitMask a.val).testBit x.val = true := by
  change (Bits.rot nonunitMask a.val).testBit x.val = true
  rw [Differences.testBit_rot nonunitMask (by decide +kernel)]
  exact nonunit_hit hx

theorem cutoff_clear_of_lt {a x : V} (h : orderKey a < orderKey x) :
    (cutoff a.val).testBit x.val = false := by
  have ho := outside_table ⟨x.val, x.val_lt⟩
  change outsideMask.testBit x.val = decide (x.val % 3 ≠ 0) at ho
  have hx := x.val_lt
  by_cases ha : a.val % 3 = 0 <;> by_cases hmod : x.val % 3 = 0
  all_goals simp [orderKey, ha, hmod] at h
  all_goals simp [cutoff, ha, Nat.testBit_two_pow_sub_one, ho, hmod, Nat.testBit_or] <;> omega

#print axioms outside_hit
#print axioms nonunit_hit
#print axioms rot_nonunit_hit
#print axioms cutoff_clear_of_lt

end Ring390.Four
