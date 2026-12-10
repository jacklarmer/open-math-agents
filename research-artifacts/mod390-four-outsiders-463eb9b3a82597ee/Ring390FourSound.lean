import Check390Semantics
import Ring390FourMasks

namespace Ring390.Four

set_option exponentiation.threshold 512

private theorem key_injective : Function.Injective orderKey := by
  intro a b he
  apply ZMod.val_injective 390
  have ha := a.val_lt
  have hb := b.val_lt
  unfold orderKey at he
  split at he <;> split at he <;> omega

private def outsiders (B : Finset V) := B.filter fun x => x.val % 3 ≠ 0

private theorem key_min {B W : Finset V} (hcard : W.card < B.card) :
    ∃ b ∈ B, b ∉ W ∧ (∀ y ∈ B, y ∉ W → orderKey b ≤ orderKey y) ∧
      ∀ y ∈ B, y ∉ insert b W → orderKey b < orderKey y := by
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (B \ W) orderKey
    (Finset.sdiff_nonempty_of_card_lt_card hcard)
  obtain ⟨hbB, hbW⟩ := Finset.mem_sdiff.mp hb
  have least (y : V) (hy : y ∈ B) (hf : y ∉ W) : orderKey b ≤ orderKey y :=
    hmin y (Finset.mem_sdiff.mpr ⟨hy,hf⟩)
  refine ⟨b, hbB, hbW, least, ?_⟩
  intro y hy hf
  apply lt_of_le_of_ne (least y hy (fun h => hf (Finset.mem_insert_of_mem h)))
  intro he
  exact hf (key_injective he ▸ Finset.mem_insert_self b W)

private theorem min_outside {B W : Finset V} {b : V}
    (hmin : ∀ y ∈ B, y ∉ W → orderKey b ≤ orderKey y)
    (hpos : 0 < (outsiders B \ W).card) : b.val % 3 ≠ 0 := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hzo, hzw⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hzB, hz3⟩ := Finset.mem_filter.mp hzo
  have hbz := hmin z hzB hzw
  change z.val % 3 ≠ 0 at hz3
  intro hb3
  unfold orderKey at hbz
  rw [if_neg (not_not_intro hb3), if_pos hz3] at hbz
  have hzlt := z.val_lt
  omega

/-- The pool contains every unused point of the putative nine-set. At least
`n - 3` of those points are outsiders, so the first four extensions survive
the additional outsider filter. The least remaining key survives every cutoff. -/
private theorem search_excludes {B : Finset V} (hcard : B.card = 9)
    (hnu : ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a)) (hU : InternalUnique B) :
    ∀ (n : ℕ) (rs : List Check.Row) (p : ℕ), Rows.OK rs → Rows.points rs ⊆ B →
      (Rows.points rs).card + n = 9 → n ≤ (outsiders B \ Rows.points rs).card + 3 →
      p < 2^390 → (∀ y ∈ B, y ∉ Rows.points rs → p.testBit y.val = true) →
      search n rs p = true → False := by
  intro n
  induction n with
  | zero =>
    intro rs p _ _ _ _ _ _ hc
    contradiction
  | succ n ih =>
    intro rs p hr hsub count quota hp choices hc
    obtain ⟨b,hb,hnew,hmin,hleast⟩ :=
      key_min (show (Rows.points rs).card < B.card by omega)
    have hpool := choices b hb hnew
    have hbbit : (eligible (n+1) p).testBit b.val = true := by
      by_cases hn : 4 ≤ n+1
      · have he := min_outside hmin (by omega)
        simp only [eligible, if_pos hn, Nat.testBit_and, hpool, outside_hit he, Bool.true_and]
      · simpa only [eligible, if_neg hn] using hpool
    have hbound : eligible (n+1) p < 2^390 := by
      unfold eligible
      split
      · exact lt_of_le_of_lt Nat.and_le_left hp
      · exact hp
    have hchoice := Pools.mem_members hbound hbbit
    obtain ⟨ts, hnext, hrows, hpts⟩ := Rows.next_sound hU hr hsub hb hnew
    change (Check.members 390 (eligible (n+1) p)).all _ = true at hc
    have hbranch := List.all_eq_true.mp hc b.val hchoice
    rw [hnext] at hbranch
    have hsubts : Rows.points ts ⊆ B := hpts ▸ Finset.insert_subset hb hsub
    apply ih ts (advance p b.val ts) hrows hsubts
    · rw [hpts, Finset.card_insert_of_notMem hnew]
      omega
    · rw [hpts, Finset.sdiff_insert]
      have hrem : (outsiders B \ Rows.points rs).card - 1 ≤
          ((outsiders B \ Rows.points rs).erase b).card := Finset.pred_card_le_card_erase
      omega
    · exact lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_left hp)
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpts] using hf
      have prior := choices y hy (fun h => fresh (Finset.mem_insert_of_mem h))
      have hcand := rot_nonunit_hit (hnu b hb y hy)
      have hcut := cutoff_clear_of_lt (hleast y hy fresh)
      have hforb := Pools.forbidden_false (Check.forbidden_clear hU hrows hsubts hy hf)
      have hfull : Check.full.testBit y.val = true :=
        (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true y.val_lt)
      simp only [advance, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
        prior, hcand, hcut, hforb, hfull]
      rfl
    · exact hbranch

/-- A checked search yields a centered subset-sum collision in every normalized
nine-set with pairwise nonunit differences and at least four outsiders. -/
theorem verify_sound (hc : verify = true) {B : Finset V} (hcard : B.card = 9)
    (h0 : 0 ∈ B) (h3 : 3 ∈ B) (hfour : 4 ≤ (B.filter fun x => x.val % 3 ≠ 0).card)
    (hnu : ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b-a)) : Collision B := by
  by_contra hn
  have hU := internalUnique_iff_noCollision.mpr hn
  have hrows : Rows.OK (Check.base 3) := Rows.base_ok (by decide) (by decide)
  have hsub : Rows.points (Check.base 3) ⊆ B := by
    simpa [Rows.base_points, Finset.insert_subset_iff] using And.intro h0 h3
  apply search_excludes hcard hnu hU 7 _ startPool hrows hsub _ _ _ _ hc
  · rw [Rows.base_points]; decide
  · have he : outsiders B \ Rows.points (Check.base 3) = outsiders B := by
      apply Finset.Subset.antisymm Finset.sdiff_subset
      intro z hz
      have hz3 := (Finset.mem_filter.mp hz).2
      change z.val % 3 ≠ 0 at hz3
      apply Finset.mem_sdiff.mpr ⟨hz, ?_⟩
      rw [Rows.base_points, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> exact hz3 (by decide)
    rw [he]
    change 7 ≤ (B.filter fun x => x.val % 3 ≠ 0).card + 3
    omega
  · exact lt_of_le_of_lt Nat.and_le_left
      (lt_of_le_of_lt Nat.and_le_left (Pools.initial_bound (by decide : 3 < 390)))
  · intro y hy hf
    have hi := Pools.initial_hit y.val_lt (Check.forbidden_clear hU hrows hsub hy hf)
    have hu : ¬ IsUnit y := by simpa only [sub_zero] using hnu 0 h0 y hy
    have hs := rot_nonunit_hit (hnu 3 h3 y hy)
    simp only [startPool, Nat.testBit_and, hi, nonunit_hit hu, Bool.true_and]
    exact hs

#print axioms verify_sound

end Ring390.Four
