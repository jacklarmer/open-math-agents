import Ring390FourSound
import Ring390Witness

namespace Ring390.Four

/-- Cardinalities realized with both prescribed points, at least four outsiders,
nonunit pair differences, and distinct centered subset sums at every anchor. -/
def realizedSizes : Set ℕ := {n | ∃ A : Finset V, A.card = n ∧ 0 ∈ A ∧ 3 ∈ A ∧
  4 ≤ (A.filter fun x => x.val % 3 ≠ 0).card ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) ∧ InternalUnique A}

theorem sharp_of_verified (hc : verify = true) : IsGreatest realizedSizes 8 := by
  classical
  constructor
  · obtain ⟨size, h0, h3, count, pair, unique⟩ := Witness.fourOutside_example
    exact ⟨Witness.fourOutside, size, h0, h3, count.ge, pair, unique⟩
  · rintro n ⟨A, rfl, h0, h3, outside, pair, unique⟩
    by_contra! tooLarge
    obtain ⟨O, hOA, hO⟩ := Finset.exists_subset_card_eq outside
    let core := insert (0 : V) (insert 3 O)
    have coreSub : core ⊆ A := Finset.insert_subset h0 (Finset.insert_subset h3
      (hOA.trans (Finset.filter_subset _ _)))
    have coreSize : core.card ≤ 9 := by
      have addThree := Finset.card_insert_le (3 : V) O
      have addZero := Finset.card_insert_le (0 : V) (insert 3 O)
      change (insert (0 : V) (insert 3 O)).card ≤ 9
      omega
    obtain ⟨B, hCB, hBA, hB⟩ := Finset.exists_subsuperset_card_eq coreSub coreSize tooLarge
    have fourSub : O ⊆ B.filter (fun x => x.val % 3 ≠ 0) := by
      intro x hx
      exact Finset.mem_filter.mpr
        ⟨hCB (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)), (Finset.mem_filter.mp (hOA hx)).2⟩
    have four := (hO ▸ Finset.card_le_card fourSub)
    have hit := verify_sound hc hB
      (hCB (Finset.mem_insert_self _ _))
      (hCB (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) four
      (fun a ha b hb => pair a (hBA ha) b (hBA hb))
    obtain ⟨a, ha, S, hS, T, hT, hne, heq⟩ := hit
    have erased := Finset.erase_subset_erase a hBA
    exact hne (unique a (hBA ha) S (hS.trans erased) T (hT.trans erased) heq)

#print axioms sharp_of_verified

end Ring390.Four
