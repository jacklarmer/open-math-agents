import Mathlib

namespace Mod330

/-- If five points each meet every handle in a row or a column, and at most two
points occupy each cell, two handles in different cells force a common axis. -/
theorem cross_grid_axis_of_pair {α : Type*} {E O : Finset α} (row col : α → ℕ)
    (hmany : 4 < O.card)
    (hcap : ∀ i j, (O.filter fun y => row y = i ∧ col y = j).card ≤ 2)
    (hcross : ∀ x ∈ E, ∀ y ∈ O, row x = row y ∨ col x = col y)
    {a b : α} (ha : a ∈ E) (hb : b ∈ E) (hdiff : row a ≠ row b ∨ col a ≠ col b) :
    ((∀ x ∈ E, row x = row a) ∧ ∀ y ∈ O, row y = row a) ∨
    ((∀ x ∈ E, col x = col a) ∧ ∀ y ∈ O, col y = col a) := by
  classical
  let cell (i j : ℕ) := O.filter fun y => row y = i ∧ col y = j
  have single (i j : ℕ) (hall : ∀ y ∈ O, row y = i ∧ col y = j) : False := by
    have sub : O ⊆ cell i j := fun y hy => Finset.mem_filter.mpr ⟨hy, hall y hy⟩
    exact (not_le_of_gt hmany) ((Finset.card_le_card sub).trans ((hcap i j).trans (by decide)))
  by_cases hr : row a = row b
  · have hc : col a ≠ col b := hdiff.resolve_left (by simpa using hr)
    have hrow (y) (hy : y ∈ O) : row y = row a := by
      have := hcross a ha y hy
      have := hcross b hb y hy
      grind
    refine Or.inl ⟨?_, hrow⟩
    intro x hx
    by_contra off
    apply single (row a) (col x)
    intro y hy
    have := hcross x hx y hy
    have := hrow y hy
    grind
  · by_cases hc : col a = col b
    · have hcol (y) (hy : y ∈ O) : col y = col a := by
        have := hcross a ha y hy
        have := hcross b hb y hy
        grind
      refine Or.inr ⟨?_, hcol⟩
      intro x hx
      by_contra off
      apply single (row x) (col a)
      intro y hy
      have := hcross x hx y hy
      have := hcol y hy
      grind
    · have sub : O ⊆ cell (row a) (col b) ∪ cell (row b) (col a) := by
        intro y hy
        simp only [cell, Finset.mem_union, Finset.mem_filter, hy, true_and]
        have := hcross a ha y hy
        have := hcross b hb y hy
        grind
      have hsum := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      have hone : (cell (row a) (col b)).card ≤ 2 := hcap _ _
      have htwo : (cell (row b) (col a)).card ≤ 2 := hcap _ _
      omega

#print axioms cross_grid_axis_of_pair

end Mod330
