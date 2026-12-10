import Np390Adj390
import Np390Check390Base
import Np390Check390Pools
import Np390Check390Ordered

namespace Mod390.Check

/-- For a valid extension, no old center can forbid the next point. -/
theorem forbidden_clear {B : Finset V} {rs : List Row} {y : V}
    (hU : Mod390.InternalUnique B) (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B)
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

/-- Along the path formed by repeatedly taking the least missing element of B,
every computed row tracks its center and every remaining point stays in the pool. -/
theorem covered_excludes {B : Finset V} (hcard : B.card = 9)
    (hU : Mod390.InternalUnique B) (hnu : Nonunit130Pairs B) :
    ∀ (n : ℕ) (rs : List Row) (pool : ℕ), Rows.OK rs → Rows.points rs ⊆ B →
      (Rows.points rs).card + n = 9 → pool < 2^390 →
      (∀ y ∈ B, y ∉ Rows.points rs → pool.testBit y.val = true) →
      covered n rs pool = true → False := by
  intro n
  induction n with
  | zero =>
    intro rs pool hr hsub _ _ _ hc
    contradiction
  | succ n ih =>
    intro rs pool hr hsub count hp choices hc
    have hlt : (Rows.points rs).card < B.card := by omega
    obtain ⟨b, hb, hnew, hsub', hcount', hleast⟩ := Ordered.exists_next_by_val hsub hlt
    have hchoice := Pools.mem_members hp (choices b hb hnew)
    obtain ⟨ts, hnext, hrows', hpts⟩ := Rows.next_sound hU hr hsub hb hnew
    change (members 390 pool).all _ = true at hc
    have hbranch := List.all_eq_true.mp hc b.val hchoice
    rw [hnext] at hbranch
    have hsubts : Rows.points ts ⊆ B := by simpa only [hpts] using hsub'
    apply ih ts (restrictedAfter pool b.val ts) hrows' hsubts
    · rw [hpts, hcount']
      omega
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (Pools.pool_bound_after pool b.val ts hp)
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpts] using hf
      rw [restrictedAfter, Nat.testBit_and, Bool.and_eq_true]
      refine ⟨?_, adj_hit (hnu b hb y hy)⟩
      exact Pools.after_hit ts y.val_lt (hleast y hy fresh)
        (choices y hy (fun e => fresh (Finset.mem_insert_of_mem e)))
        (forbidden_clear hU hrows' hsubts hy hf)
    · exact hbranch

/-- If the exhaustive seven-point extension search returns true, a nine-set
containing the two seed points cannot have distinct centered sums at every anchor. -/
theorem verify_sound {g : ℕ} (hg : 0 < g) (hg' : g < 390) (hcheck : verify g = true)
    {B : Finset V} (hcard : B.card = 9) (h0 : 0 ∈ B) (hpiv : (g : V) ∈ B)
    (hU : InternalUnique B) (hnu : Nonunit130Pairs B) : False := by
  have hsub : Rows.points (base g) ⊆ B := by
    rw [Rows.base_points g]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hpiv)
  apply covered_excludes hcard hU hnu 7 (base g) (firstPool g) (Rows.base_ok hg hg') hsub _
    (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left (Pools.initial_bound hg'))) _ hcheck
  · have hne : (0 : V) ≠ (g : V) := by
      intro he
      have he' := congrArg ZMod.val he
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt hg'] at he'
      omega
    simp [Rows.base_points, hne]
  · intro y hy hf
    have hinit := Pools.initial_hit y.val_lt (forbidden_clear hU (Rows.base_ok hg hg') hsub hy hf)
    have hu0 := adj_hit (hnu 0 h0 y hy)
    have hug := adj_hit (hnu (g : V) hpiv y hy)
    simp only [ZMod.val_zero] at hu0
    rw [ZMod.val_natCast_of_lt hg'] at hug
    simp [firstPool,Nat.testBit_and,hinit,hu0,hug]

#print axioms verify_sound
end Mod390.Check

