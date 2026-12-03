import CrossGridCore
import GridArithmetic
import GridCapacity
import GridClosure
import GlobalPivot

namespace Mod330

private theorem parity_split (B : Finset V) :
    (B.filter fun x => x.val % 2 = 0).card + (B.filter fun x => x.val % 2 = 1).card = B.card := by
  have eq : (B.filter fun x => ¬ x.val % 2 = 0) = B.filter fun x => x.val % 2 = 1 := by
    ext x
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    omega
  simpa only [← eq] using B.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)

/-- With opposite-parity gcds at least five, zero is the only possible even
residue. Two even residues would force a constant coordinate modulo 5 or 11
for the whole set, contrary to generation. -/
theorem cross_grid_even_singleton {B : Finset V} {g : ℕ} (hB : Bad B)
    (hEven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : CrossGcdMin B g) (hg : 5 ≤ g) :
    B.filter (fun x => x.val % 2 = 0) = {0} := by
  classical
  let E := B.filter fun x => x.val % 2 = 0
  let O := B.filter fun x => x.val % 2 = 1
  have e0 : (0 : V) ∈ E := Finset.mem_filter.mpr ⟨hB.2.1, by decide⟩
  have hmany : 4 < O.card := by
    have := parity_split B
    have := hB.1
    dsimp [O]
    omega
  have hcross (x) (hx : x ∈ E) (y) (hy : y ∈ O) :
      x.val % 5 = y.val % 5 ∨ x.val % 11 = y.val % 11 := by
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, ho⟩ := Finset.mem_filter.mp hy
    exact grid_cross_agree x y (by omega) (hg.trans (hmin x hx he y hy ho))
  have parts (x : V) (hx : x ∈ B) : x ∈ E ∨ x ∈ O := by
    by_cases he : x.val % 2 = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, he⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hx, by omega⟩)
  change E = {0}
  ext b
  rw [Finset.mem_singleton]
  constructor
  · intro hb
    by_contra hn
    obtain ⟨hbB, hbe⟩ := Finset.mem_filter.mp hb
    have diff : (0 : V).val % 5 ≠ b.val % 5 ∨ (0 : V).val % 11 ≠ b.val % 11 := by
      by_contra! heq
      apply hn
      exact grid_same_mod110_eq hB hbB hB.2.1 (grid_same_110 b 0 (by simpa using hbe)
        heq.1.symm heq.2.symm)
    obtain row | column := cross_grid_axis_of_pair (fun x : V => x.val % 5)
      (fun x : V => x.val % 11) hmany
      (grid_cell_le_two hB (Finset.filter_subset _ B)) hcross e0 hb diff
    · apply not_all_same_mod_of_generation (B := B) (d := 5) (c := (0 : V).val % 5)
        (by decide) (by decide) hB.2.1 hB.2.2.1
      intro x hx
      exact (parts x hx).elim (row.1 x) (row.2 x)
    · apply not_all_same_mod_of_generation (B := B) (d := 11) (c := (0 : V).val % 11)
        (by decide) (by decide) hB.2.1 hB.2.2.1
      intro x hx
      exact (parts x hx).elim (column.1 x) (column.2 x)
  · rintro rfl
    exact e0

theorem cross_grid_eight_odds {B : Finset V} {g : ℕ} (hB : Bad B)
    (hEven : (B.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : CrossGcdMin B g) (hg : 5 ≤ g) :
    (B.filter fun x => x.val % 2 = 1).card = 8 := by
  have hsplit := parity_split B
  rw [cross_grid_even_singleton hB hEven hmin hg, Finset.card_singleton, hB.1] at hsplit
  omega

#print axioms cross_grid_even_singleton
#print axioms cross_grid_eight_odds

end Mod330
