import Check130Semantics
import ExceptionCheck

namespace Mod130.Except

/-- A difference absent from a six-set is absent from the union of the tracked rows
for any valid partial subset. -/
theorem missing_bit_false {B : Finset V} {d : V} {rs : List Check.Row}
    (hmissing : ∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d)
    (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B) :
    (unionRows rs).testBit d.val = false := by
  unfold unionRows
  apply List.foldlRecOn (motive := fun m : ℕ => m.testBit d.val = false)
  · simp
  · intro m hm r hrmem
    have row : r.2.testBit d.val = false := by
      apply Bool.eq_false_iff.mpr
      intro bit
      obtain ⟨S, hS, T, hT, he⟩ := ((hr.2 r hrmem).2.2 d).mp bit
      exact hmissing _ (hsub (Rows.row_mem hrmem))
        ⟨S,hS.trans (Finset.erase_subset_erase _ hsub),
          T,hT.trans (Finset.erase_subset_erase _ hsub),he⟩
    simp only [Nat.testBit_or,hm,row,Bool.false_or]

theorem missing_not_full {B : Finset V} {d : V} {rs : List Check.Row}
    (hmissing : ∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d)
    (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B) : unionRows rs ≠ Check.full := by
  intro h
  have absent := missing_bit_false hmissing hr hsub
  have bit : Check.full.testBit d.val = true :=
    (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true d.val_lt)
  rw [h, bit] at absent
  contradiction

private theorem covered_sound {B : Finset V} {d : V} (hcard : B.card = 6)
    (hU : InternalUnique B) (hmissing : ∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d) :
    ∀ (n : ℕ) (rs : List Check.Row) (pool : ℕ), Rows.OK rs → Rows.points rs ⊆ B →
      (Rows.points rs).card + n = 6 → pool < 2^130 →
      (∀ y ∈ B, y ∉ Rows.points rs → pool.testBit y.val = true) →
      covered n rs pool = true →
      ∃ ts : List Check.Row, Rows.OK ts ∧ Rows.points ts = B ∧
        leaf ts = true ∧ unionRows ts ≠ Check.full := by
  intro n
  induction n with
  | zero =>
    intro rs pool hr hsub count _ _ hc
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨rs,hr,heq,hc,missing_not_full hmissing hr hsub⟩
  | succ n ih =>
    intro rs pool hr hsub count hp choices hc
    have hlt : (Rows.points rs).card < B.card := by omega
    obtain ⟨b,hb,hnew,hsub',hcount',hleast⟩ := Ordered.exists_next_by_val hsub hlt
    have hchoice := Pools.mem_members hp (choices b hb hnew)
    obtain ⟨ts,hnext,hrows',hpts⟩ := Rows.next_sound hU hr hsub hb hnew
    simp only [covered, Bool.or_eq_true, beq_iff_eq] at hc
    have hbranch := List.all_eq_true.mp (hc.resolve_left (missing_not_full hmissing hr hsub)) b.val hchoice
    rw [hnext] at hbranch
    have hsubts : Rows.points ts ⊆ B := by simpa only [hpts] using hsub'
    apply ih ts (Check.after pool b.val ts) hrows' hsubts
    · rw [hpts, hcount']; omega
    · exact Pools.pool_bound_after pool b.val ts hp
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpts] using hf
      exact Pools.after_hit ts y.val_lt (hleast y hy fresh)
        (choices y hy (fun e => fresh (Finset.mem_insert_of_mem e)))
        (Check.forbidden_clear hU hrows' hsubts hy hf)
    · exact hbranch

/-- The least-unused-point search visits a terminal state whose rows track exactly
the six given points whenever they omit a centered difference at every anchor. -/
theorem verify_sound {B : Finset V} (hcheck : verify = true) (hcard : B.card = 6)
    (h0 : 0 ∈ B) (h1 : 1 ∈ B) (hU : InternalUnique B) {d : V}
    (hmissing : ∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d) :
    ∃ rs : List Check.Row, Rows.OK rs ∧ Rows.points rs = B ∧
      leaf rs = true ∧ unionRows rs ≠ Check.full := by
  have hsub : Rows.points (Check.base 1) ⊆ B := by
    simpa [Rows.base_points, Finset.insert_subset_iff] using And.intro h0 h1
  have hrows : Rows.OK (Check.base 1) := Rows.base_ok (by decide) (by decide)
  apply covered_sound hcard hU hmissing 4 (Check.base 1) (Check.initialPool 1)
    hrows hsub _ (Pools.initial_bound (by decide)) _ hcheck
  · rw [Rows.base_points]; decide
  · intro y hy hf
    exact Pools.initial_hit y.val_lt (Check.forbidden_clear hU hrows hsub hy hf)

#print axioms verify_sound
end Mod130.Except
