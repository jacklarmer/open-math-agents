import SixBaseRows
import SixPools
import SixOrdered
import SixSupportBridge

namespace Mod110.Check

/-- For a valid extension, no old center can forbid the next point. -/
private theorem forbidden_clear {B : Finset V} {rs : List Row} {y : V}
    (hU : Mod330.InternalUnique B) (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B)
    (hy : y ∈ B) (hf : y ∉ Rows.points rs) :
    ∀ r ∈ rs, (rot r.2 r.1).testBit y.val = false := by
  intro r h
  obtain ⟨hb, hm⟩ := hr.2 r h
  have ha := Rows.row_mem h
  have hya : y ≠ (r.1 : V) := fun e => hf (e ▸ ha)
  have hnew : insert y ((Rows.points rs).erase (r.1 : V)) ⊆ B.erase (r.1 : V) :=
    Finset.insert_subset (Finset.mem_erase.mpr ⟨hya, hy⟩) (Finset.erase_subset_erase _ hsub)
  have hrow := Differences.candidateBit_false (internalUnique_iff_noCollision.mp hU)
    (hsub ha) hnew hm (fun e => hf (Finset.mem_erase.mp e).2)
  have hval : (r.1 : V).val = r.1 := ZMod.val_natCast_of_lt hb
  simpa only [hval, show rot = Bits.rot from rfl] using hrow

private theorem rows_missing {B : Finset V} {d : V} {rs : List Row}
    (hm : ∀ a ∈ B, ¬ Mod330.SameDifference a B d)
    (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B) : unionRows rs ≠ full := by
  apply Pools.union_not_full d.val_lt
  intro r h
  exact missingDifference_bit_false hm (hsub (Rows.row_mem h))
    (Finset.erase_subset_erase _ hsub) (hr.2 r h).2

/-- Along the path formed by repeatedly taking the least missing element of B,
every computed row tracks its center and every remaining point stays in the pool. -/
private theorem covered_excludes {B : Finset V} {d : V} (hcard : B.card = 6)
    (hU : Mod330.InternalUnique B) (hmissing : ∀ a ∈ B, ¬ Mod330.SameDifference a B d) :
    ∀ (n : ℕ) (rs : List Row) (pool : ℕ), Rows.OK rs → Rows.points rs ⊆ B →
      (Rows.points rs).card + n = 6 → pool < 2^110 →
      (∀ y ∈ B, y ∉ Rows.points rs → pool.testBit y.val = true) →
      covered n rs pool = true → False := by
  intro n
  induction n with
  | zero =>
    intro rs pool hr hsub _ _ _ hc
    exact rows_missing hmissing hr hsub (beq_iff_eq.mp hc)
  | succ n ih =>
    intro rs pool hr hsub count hp choices hc
    have hlt : (Rows.points rs).card < B.card := by omega
    obtain ⟨b, hb, hnew, hsub', hcount', hleast⟩ := Ordered.exists_next_by_val hsub hlt
    have hchoice := Pools.mem_members hp (choices b hb hnew)
    obtain ⟨ts, hnext, hrows', hpts⟩ := Rows.next_sound hU hr hsub hb hnew
    simp only [covered, Bool.or_eq_true, beq_iff_eq] at hc
    have hbranch := List.all_eq_true.mp (hc.resolve_left (rows_missing hmissing hr hsub))
      b.val hchoice
    rw [hnext] at hbranch
    have hsubts : Rows.points ts ⊆ B := by simpa only [hpts] using hsub'
    apply ih ts (after pool b.val ts) hrows' hsubts
    · rw [hpts, hcount']
      omega
    · exact Pools.pool_bound_after pool b.val ts hp
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpts] using hf
      exact Pools.after_hit ts y.val_lt (hleast y hy fresh)
        (choices y hy (fun e => fresh (Finset.mem_insert_of_mem e)))
        (forbidden_clear hU hrows' hsubts hy hf)
    · exact hbranch

/-- A passing executable certificate rules out six residues containing 0 and 1
with unique centered subset sums and a difference missed at every center. -/
theorem verify_sound (hcheck : verify = true) {B : Finset V} (hcard : B.card = 6)
    (h0 : 0 ∈ B) (h1 : 1 ∈ B) (hU : Mod330.InternalUnique B) {d : V}
    (hmissing : ∀ a ∈ B, ¬ Mod330.SameDifference a B d) : False := by
  have hsub : Rows.points base ⊆ B := by
    rw [Rows.base_points]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h1)
  apply covered_excludes hcard hU hmissing 4 base initialPool Rows.base_ok hsub _ Pools.initial_bound _ hcheck
  · rw [Rows.base_points]
    decide
  · intro y hy hf
    exact Pools.initial_hit y.val_lt (forbidden_clear hU Rows.base_ok hsub hy hf)

#print axioms verify_sound

end Mod110.Check
