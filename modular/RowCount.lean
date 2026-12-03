import Basic

namespace Mod330

private theorem filtered_row_card (P : ℕ → Prop) [DecidablePred P] (rows : List (ℕ × ℕ))
    (hn : (rows.map fun z => (z.1 : V)).Nodup) (hb : ∀ z ∈ rows, z.1 < 330) :
    (rows.filter fun z => decide (P z.1)).length =
      ((rows.map fun z => (z.1 : V)).toFinset.filter fun x => P x.val).card := by
  rw [hn.card_eq_countP, List.countP_map, List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro z hz
  simp only [Function.comp_apply, ZMod.val_natCast_of_lt (hb z hz)]

theorem row_count_le (P : ℕ → Prop) [DecidablePred P] (rows : List (ℕ × ℕ)) (A : Finset V)
    (hn : (rows.map fun z => (z.1 : V)).Nodup)
    (hmem : ∀ z ∈ rows, z.1 < 330 ∧ (z.1 : V) ∈ A) :
    (rows.filter fun z => decide (P z.1)).length ≤ (A.filter fun x => P x.val).card := by
  rw [filtered_row_card P rows hn (fun z hz => (hmem z hz).1)]
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact (hmem z hz).2

/-- A fresh point satisfying the predicate leaves one slot beyond every qualifying row. -/
theorem row_count_lt_of_fresh (P : ℕ → Prop) [DecidablePred P] (rows : List (ℕ × ℕ))
    (A : Finset V) {b : V} (hn : (rows.map fun z => (z.1 : V)).Nodup)
    (hmem : ∀ z ∈ rows, z.1 < 330 ∧ (z.1 : V) ∈ A)
    (hb : b ∈ A) (hfresh : b ∉ (rows.map fun z => (z.1 : V)).toFinset) (hPb : P b.val) :
    (rows.filter fun z => decide (P z.1)).length < (A.filter fun x => P x.val).card := by
  have bound := row_count_le P rows (A.erase b) hn (by
    intro z hz
    refine ⟨(hmem z hz).1, Finset.mem_erase.mpr ⟨?_, (hmem z hz).2⟩⟩
    exact fun he => hfresh (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, he⟩)))
  have erased : ((A.erase b).filter fun x => P x.val) = (A.filter fun x => P x.val).erase b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [erased] at bound
  have mem : b ∈ A.filter (fun x => P x.val) := Finset.mem_filter.mpr ⟨hb, hPb⟩
  exact lt_of_le_of_lt bound (Finset.card_erase_lt_of_mem mem)

namespace Pruning

theorem row_count_eq (rows : List (ℕ × ℕ)) (d r : ℕ)
    (hn : (rows.map fun z => (z.1 : V)).Nodup) (hb : ∀ z ∈ rows, z.1 < 330) :
    (rows.filter fun z => z.1 % d == r).length =
      ((rows.map fun z => (z.1 : V)).toFinset.filter fun x => x.val % d = r).card := by
  rw [← filtered_row_card (fun n => n % d = r) rows hn hb]
  apply congrArg List.length
  apply List.filter_congr
  intro z _
  by_cases h : z.1 % d = r <;> simp [h]

end Pruning
end Mod330
