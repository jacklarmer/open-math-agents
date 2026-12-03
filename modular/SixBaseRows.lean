import SixRows

namespace Mod110.Rows

open Differences

theorem base_points : points Check.base = ({0, 1} : Finset V) := by
  decide

/-- Both seed masks contain the three differences 0, 1, and −1. -/
theorem base_ok : OK Check.base := by
  refine ⟨by decide, ?_⟩
  intro r hr
  simp only [Check.base, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · change 0 < 110 ∧ TracksD _ 0 ((points Check.base).erase 0)
    rw [base_points, show ({0, 1} : Finset V).erase 0 = {1} by decide]
    refine ⟨by decide, ?_⟩
    have hm := tracksD_insert (tracksD_empty (0 : V)) (Finset.notMem_empty (1 : V))
    convert hm using 1 <;> decide
  · change 1 < 110 ∧ TracksD _ 1 ((points Check.base).erase 1)
    rw [base_points, show ({0, 1} : Finset V).erase 1 = {0} by decide]
    refine ⟨by decide, ?_⟩
    have hm := tracksD_insert (tracksD_empty (1 : V)) (Finset.notMem_empty (0 : V))
    convert hm using 1 <;> decide

#print axioms base_ok
#print axioms base_points

end Mod110.Rows
