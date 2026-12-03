import ThreeOdd

namespace GDLConstruction
open OMA.S_arxiv_1908_11300

/-- A labeling of the four-cycle and three directed triangles, in cycle order. -/
theorem four_three_triangles : HasGDL [4, 3, 3, 3] := by
  let f : Vert [4, 3, 3, 3] → ℕ := fun ⟨i, j⟩ =>
    match i.1, j.1 with
    | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 10 | 0, _ => 1
    | 1, 0 => 9 | 1, 1 => 6 | 1, _ => 4
    | 2, 0 => 7 | 2, 1 => 8 | 2, _ => 11
    | _, 0 => 0 | _, 1 => 12 | _, _ => 5
  apply of_nat f
  · dsimp only [f]; decide
  · unfold Function.Injective; dsimp only [f]; decide
  · unfold Function.Injective; dsimp only [f]; decide

private theorem triple_long_last (x y z : ℕ)
    (hx : 3 ≤ x ∧ x % 2 = 1) (hy : 3 ≤ y ∧ y % 2 = 1) (hz : 5 ≤ z ∧ z % 2 = 1) :
    HasGDL [x, y, z, 4] := by
  have h := triple_long ((z - 5) / 2) ((y - 3) / 2) ((x - 3) / 2)
  rwa [show 5 + 2 * ((z - 5) / 2) = z by omega,
       show 3 + 2 * ((y - 3) / 2) = y by omega,
       show 3 + 2 * ((x - 3) / 2) = x by omega] at h

/-- A four-cycle and any three directed odd cycles of length at least three have a gdl. -/
theorem four_three_odd (x y z : ℕ)
    (hx : 3 ≤ x ∧ x % 2 = 1) (hy : 3 ≤ y ∧ y % 2 = 1) (hz : 3 ≤ z ∧ z % 2 = 1) :
    HasGDL [4, x, y, z] := by
  by_cases hx5 : 5 ≤ x
  · apply perm _ (triple_long_last y z x hy hz ⟨hx5, hx.2⟩)
    rw [List.perm_iff_count]; intro q; simp only [List.count_cons, List.count_nil]; omega
  by_cases hy5 : 5 ≤ y
  · apply perm _ (triple_long_last x z y hx hz ⟨hy5, hy.2⟩)
    rw [List.perm_iff_count]; intro q; simp only [List.count_cons, List.count_nil]; omega
  by_cases hz5 : 5 ≤ z
  · apply perm _ (triple_long_last x y z hx hy ⟨hz5, hz.2⟩)
    rw [List.perm_iff_count]; intro q; simp only [List.count_cons, List.count_nil]; omega
  have ex : x = 3 := by omega
  have ey : y = 3 := by omega
  have ez : z = 3 := by omega
  subst x; subst y; subst z
  exact four_three_triangles

/-- The length-three case of the reduction's four-cycle hypothesis H2. -/
theorem four_three_odd_list (ks : List ℕ) (hlen : ks.length = 3)
    (hodd : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) : HasGDL (4 :: ks) := by
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hlen
  exact four_three_odd x y z (hodd x (by simp)) (hodd y (by simp)) (hodd z (by simp))

#print axioms four_three_triangles
#print axioms four_three_odd
#print axioms four_three_odd_list
end GDLConstruction
