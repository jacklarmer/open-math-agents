import Check130Semantics

namespace Mod130.Check

/-- The residues sharing a nonunit difference with each of 0, 2, and 15. -/
def mixedAllowed : ℕ := 1496761968000829045703691377969234949

def mixedRows : List Row := (next (base 2) 15).getD []

def mixedPool : ℕ := mixedAllowed &&& (full ^^^ forbidden mixedRows)

private theorem allowed_hit : ∀ y : V, ¬ y.val.Coprime 130 →
    ¬ (y-2).val.Coprime 130 → ¬ (y-15).val.Coprime 130 →
    mixedAllowed.testBit y.val = true := by decide +kernel

private theorem not_coprime {x : V} (hu : ¬ IsUnit x) : ¬ x.val.Coprime 130 := by
  intro hc
  exact hu (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 130).mpr hc)

/-- Kernel evaluation after fixing three points leaves at most sixteen nonseed candidates. -/
theorem mixed_checked : covered 4 mixedRows mixedPool = true := by decide +kernel

/-- Seven internally collision-free points containing the mixed seed force some unit difference. -/
theorem mixed_excludes {B : Finset V} (hcard : B.card = 7) (h0 : 0 ∈ B)
    (h2 : 2 ∈ B) (h15 : 15 ∈ B) (hU : InternalUnique B)
    (hnu : ∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y-x)) : False := by
  have baseOK := Rows.base_ok (g := 2) (by decide) (by decide)
  have baseSub : Rows.points (base 2) ⊆ B := by
    rw [Rows.base_points]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h2)
  have fresh : (15 : V) ∉ Rows.points (base 2) := by decide +kernel
  obtain ⟨rs, hnext, hrows, hpoints⟩ := Rows.next_sound hU baseOK baseSub h15 fresh
  have hsame : rs = mixedRows := by
    unfold mixedRows
    simpa only [show (15 : V).val = 15 by decide, hnext] using
      (show rs = (next (base 2) (15 : V).val).getD [] by simp [hnext])
  subst rs
  have incl : Rows.points mixedRows ⊆ B := by
    rw [hpoints]
    exact Finset.insert_subset h15 baseSub
  apply covered_excludes hcard hU 4 mixedRows mixedPool hrows incl (by decide +kernel)
    (by decide +kernel) _ mixed_checked
  intro y hy hf
  have ha := allowed_hit y (not_coprime (by simpa using hnu 0 h0 y hy))
    (not_coprime (hnu 2 h2 y hy)) (not_coprime (hnu 15 h15 y hy))
  have hfor := Pools.forbidden_false (forbidden_clear hU hrows incl hy hf)
  have hfull : full.testBit y.val = true :=
    (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true y.val_lt)
  simp only [mixedPool, Nat.testBit_and, Nat.testBit_xor, ha, hfull, hfor]
  rfl

#print axioms mixed_checked
#print axioms mixed_excludes

end Mod130.Check
