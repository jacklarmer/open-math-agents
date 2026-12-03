import Basic

namespace Mod330

/-- Odd representatives in the zero class modulo `d`. -/
def midOddMultiples (A : Finset V) (d : ℕ) : Finset V :=
  A.filter fun x => x.val % 2 = 1 ∧ x.val % d = 0

/-- Exact counts and occupied zero classes in a normalized middle-root candidate. -/
structure MidRootConstraints (A : Finset V) : Prop where
  odd_card : (A.filter fun x => x.val % 2 = 1).card = 5
  even_card : (A.filter fun x => x.val % 2 = 0).card = 4
  odd_eleven_card : (midOddMultiples A 11).card = 3
  odd_fifteen_card : (midOddMultiples A 15).card = 2
  odd_disjoint : Disjoint (midOddMultiples A 11) (midOddMultiples A 15)
  eleven_class : (A.filter fun x => x.val % 11 = 0) = insert 0 (midOddMultiples A 11)
  fifteen_class : (A.filter fun x => x.val % 15 = 0) = insert 0 (midOddMultiples A 15)
  even_in_classes :
    (A.filter fun x => x.val % 2 = 0 ∧ (x.val % 11 = 0 ∨ x.val % 15 = 0)) = {0}

private theorem insert_zero_subset_class {A : Finset V} (h0 : 0 ∈ A) (d : ℕ) :
    insert 0 (midOddMultiples A d) ⊆ A.filter fun x => x.val % d = 0 := by
  refine Finset.insert_subset (by simp [h0]) ?_
  intro x hx
  obtain ⟨hxA, _, hxd⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxA, hxd⟩

private theorem card_insert_zero_odd (A : Finset V) (d : ℕ) :
    (insert 0 (midOddMultiples A d)).card = (midOddMultiples A d).card + 1 :=
  Finset.card_insert_of_notMem (by simp [midOddMultiples])

private theorem even_in_saturated_class {A : Finset V} {d : ℕ} {x : V}
    (hclass : (A.filter fun z => z.val % d = 0) = insert 0 (midOddMultiples A d))
    (hx : x ∈ A) (he : x.val % 2 = 0) (hd : x.val % d = 0) : x = 0 := by
  have hmem : x ∈ A.filter fun z => z.val % d = 0 := Finset.mem_filter.mpr ⟨hx, hd⟩
  rw [hclass, Finset.mem_insert] at hmem
  rcases hmem with hz | ho
  · exact hz
  · have := (Finset.mem_filter.mp ho).2.1
    omega

/-- Zero uses one place in each class. The other five available places must
cover all five or more odd representatives, forcing equality in both bounds. -/
theorem mid_root_constraints {A : Finset V} (hA : A.card = 9) (h0 : 0 ∈ A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hc : ∀ x ∈ A, x.val % 2 = 1 → x.val % 11 = 0 ∨ x.val % 15 = 0)
    (h11 : (A.filter fun x => x.val % 11 = 0).card ≤ 4)
    (h15 : (A.filter fun x => x.val % 15 = 0).card ≤ 3) : MidRootConstraints A := by
  let odds := A.filter fun x => x.val % 2 = 1
  have hpar (x : V) : (¬ x.val % 2 = 0) ↔ x.val % 2 = 1 := by omega
  have hsum : (A.filter fun x => x.val % 2 = 0).card + odds.card = 9 := by
    simpa only [odds, hpar, hA] using
      (Finset.card_filter_add_card_filter_not (s := A) (fun x => x.val % 2 = 0))
  have hu : midOddMultiples A 11 ∪ midOddMultiples A 15 = odds := by
    ext x
    simp only [midOddMultiples, odds, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, ho, _⟩ | ⟨hx, ho, _⟩) <;> exact ⟨hx, ho⟩
    · rintro ⟨hx, ho⟩
      rcases hc x hx ho with h | h
      · exact Or.inl ⟨hx, ho, h⟩
      · exact Or.inr ⟨hx, ho, h⟩
  have hcount := Finset.card_union_add_card_inter (midOddMultiples A 11) (midOddMultiples A 15)
  rw [hu] at hcount
  have b11 := Finset.card_le_card (insert_zero_subset_class h0 11)
  have b15 := Finset.card_le_card (insert_zero_subset_class h0 15)
  rw [card_insert_zero_odd] at b11 b15
  have n11 : (midOddMultiples A 11).card = 3 := by omega
  have n15 : (midOddMultiples A 15).card = 2 := by omega
  have sat11 := (Finset.eq_of_subset_of_card_le (insert_zero_subset_class h0 11)
    (by rw [card_insert_zero_odd, n11]; exact h11)).symm
  have sat15 := (Finset.eq_of_subset_of_card_le (insert_zero_subset_class h0 15)
    (by rw [card_insert_zero_odd, n15]; exact h15)).symm
  refine ⟨(show odds.card = 5 by omega), by omega, n11, n15, ?_, sat11, sat15, ?_⟩
  · apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply Finset.card_eq_zero.mp
    omega
  · ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, heven, hd | hd⟩
      · exact even_in_saturated_class sat11 hx heven hd
      · exact even_in_saturated_class sat15 hx heven hd
    · rintro rfl
      simp [h0]

#print axioms mid_root_constraints

end Mod330
