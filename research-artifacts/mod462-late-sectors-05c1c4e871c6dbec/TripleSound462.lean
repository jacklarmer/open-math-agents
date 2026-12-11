import TripleSearch462
import Check462Semantics

namespace Mod462.Triples

set_option exponentiation.threshold 512

def Allowed (m : Nat) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ y ∈ A, (adj m a.val).testBit y.val = true

private theorem domain_long_enough {A W : Finset V} {p n : Nat} (hsub : W ⊆ A)
    (hc : A.card = W.card + n) (bound : p < 2^462)
    (choices : ∀ y ∈ A, y ∉ W → p.testBit y.val = true) :
    n ≤ (Check.members 462 p).length := by
  have maps : Set.MapsTo ZMod.val ((A \ W : Finset V) : Set V)
      (((Check.members 462 p).toFinset : Finset ℕ) : Set ℕ) := by
    intro y hy
    obtain ⟨ha, hw⟩ := Finset.mem_sdiff.mp hy
    exact List.mem_toFinset.mpr (Pools.mem_members bound (choices y ha hw))
  have ncard := Finset.card_le_card_of_injOn _ maps (ZMod.val_injective 462).injOn
  rw [Finset.card_sdiff_of_subset hsub, hc, Nat.add_sub_cancel_left] at ncard
  exact ncard.trans (List.toFinset_card_le _)

private theorem covered_excludes {A : Finset V} {m : Nat} (hc : A.card = 9)
    (hu : InternalUnique A) (hadj : Allowed m A) :
    ∀ (n : ℕ) (rs : List Check.Row) (p : ℕ), Rows.OK rs → Rows.points rs ⊆ A →
      (Rows.points rs).card + n = 9 → p < 2^462 →
      (∀ y ∈ A, y ∉ Rows.points rs → p.testBit y.val = true) →
      covered m n rs p = true → False := by
  intro n
  induction n with
  | zero =>
    intro rs p _ _ _ _ _ h
    contradiction
  | succ n ih =>
    intro rs p hr hsub count bound choices h
    obtain ⟨b,hb,hnew,hsub',count',least⟩ :=
      Ordered.exists_next_by_val hsub (show (Rows.points rs).card < A.card by omega)
    have hchoice := Pools.mem_members bound (choices b hb hnew)
    obtain ⟨ts,hnext,ht,hpt⟩ := Rows.next_sound hu hr hsub hb hnew
    have enough := domain_long_enough hsub (hc.trans count.symm) bound choices
    rw [covered, if_neg (Nat.not_lt.mpr enough)] at h
    have branch := List.all_eq_true.mp h b.val hchoice
    rw [hnext] at branch
    have hsubts : Rows.points ts ⊆ A := hpt ▸ hsub'
    apply ih ts (after m p b.val ts) ht hsubts
    · rw [hpt,count']; omega
    · exact lt_of_le_of_lt Nat.and_le_left (Pools.pool_bound_after p b.val ts bound)
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpt] using hf
      rw [after, Nat.testBit_and, Bool.and_eq_true]
      refine ⟨?_, hadj b hb y hy⟩
      exact Pools.after_hit ts y.val_lt (least y hy fresh)
        (choices y hy (fun e => fresh (Finset.mem_insert_of_mem e)))
        (Check.forbidden_clear hu ht hsubts hy hf)
    · exact branch

/-- A passing Boolean certificate excludes any nine-set obeying the adjacency
mask and containing the three fixed, distinct residues. -/
theorem verify_sound {m g : ℕ} {b : V} (hgpos : 0 < g) (hglt : g < 462)
    (hb0 : b ≠ 0) (hbg : b ≠ (g : V)) (hcheck : verifyTriple m g b.val = true)
    {A : Finset V} (hc : A.card = 9) (h0 : 0 ∈ A) (hg : (g : V) ∈ A) (hb : b ∈ A)
    (hadj : Allowed m A) : Collision A := by
  by_contra hn
  have hu := internalUnique_iff_noCollision.mpr hn
  have vg : (g : V).val = g := ZMod.val_natCast_of_lt hglt
  have hg0 : (0 : V) ≠ (g : V) := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_zero, vg] at hv
    omega
  have base_sub : Rows.points (Check.base g) ⊆ A := by
    rw [Rows.base_points]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hg)
  have fresh : b ∉ Rows.points (Check.base g) := by
    simp only [Rows.base_points, Finset.mem_insert, Finset.mem_singleton]
    exact not_or_intro hb0 hbg
  obtain ⟨rs,hnext,hr,pts⟩ := Rows.next_sound hu (Rows.base_ok hgpos hglt) base_sub hb fresh
  have eq : rows g b.val = rs := by simp only [rows,hnext,Option.getD_some]
  rw [← eq] at hr pts
  have incl : Rows.points (rows g b.val) ⊆ A := pts ▸ Finset.insert_subset hb base_sub
  apply covered_excludes hc hu hadj 6 _ (pool m g b.val) hr incl _ _ _ hcheck
  · rw [pts, Finset.card_insert_of_notMem fresh, Rows.base_points]
    simp [hg0]
  · unfold pool
    repeat' apply lt_of_le_of_lt Nat.and_le_left
    decide +kernel
  · intro y hy hf
    have hfor := Pools.forbidden_false (Check.forbidden_clear hu hr incl hy hf)
    have hfull : Check.full.testBit y.val = true :=
      (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true y.val_lt)
    have a0 := hadj 0 h0 y hy
    have ag := hadj (g : V) hg y hy
    have ab := hadj b hb y hy
    rw [ZMod.val_zero] at a0
    rw [vg] at ag
    simp only [pool, Nat.testBit_and, Nat.testBit_xor, hfull, a0, ag, ab, hfor]
    rfl

private theorem mask_allowed {m d : Nat} {A : Finset V} (hm : m < 2^462)
    (hbits : ∀ i : Fin 462, i.val.gcd d ≠ 1 → m.testBit i.val = true)
    (hA : ∀ a ∈ A, ∀ y ∈ A, (y-a).val.gcd d ≠ 1) : Allowed m A := by
  intro a ha y hy
  change (Bits.rot m a.val).testBit y.val = true
  rw [Differences.testBit_rot m hm a y]
  exact hbits ⟨(y-a).val,(y-a).val_lt⟩ (hA a ha y hy)

theorem allowed_nonunit {A : Finset V} (hnu : ∀ a ∈ A, ∀ y ∈ A, ¬ IsUnit (y-a)) :
    Allowed nonunit462 A := by
  apply mask_allowed (d := 462) (by decide +kernel) (by decide +kernel)
  intro a ha y hy hv
  apply hnu a ha y hy
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (y-a).val 462).mpr hv

theorem allowed_nonunit154 {A : Finset V}
    (hnu : ∀ a ∈ A, ∀ y ∈ A, (y-a).val.gcd 154 ≠ 1) : Allowed nonunit154 A :=
  mask_allowed (d := 154) (by decide +kernel) (by decide +kernel) hnu

#print axioms verify_sound
#print axioms allowed_nonunit
#print axioms allowed_nonunit154

end Mod462.Triples
