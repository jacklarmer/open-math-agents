import Np390Check390Rows

namespace Mod390.Rows

open Differences

theorem base_points (g : ℕ) : points (Check.base g) = ({0, (g : V)} : Finset V) := by
  simp [points, Check.base]

private theorem singleton_row (a x : V) :
    TracksD (Check.extend 1 a.val x.val) a {x} := by
  rw [Check.extend, gap_val, gap_val]
  exact tracksD_insert (tracksD_empty a) (Finset.notMem_empty x)

/-- Each seed row tracks differences of the singleton consisting of the other seed point. -/
theorem base_ok {g : ℕ} (hpos : 0 < g) (hlt : g < 390) : OK (Check.base g) := by
  have hv : (g : V).val = g := ZMod.val_natCast_of_lt hlt
  have hne : (g : V) ≠ 0 := by
    intro he
    rw [he, ZMod.val_zero] at hv
    omega
  refine ⟨by simp [Check.base, hne.symm], ?_⟩
  intro r hr
  simp only [Check.base, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · change 0 < 390 ∧ TracksD _ 0 ((points (Check.base g)).erase 0)
    rw [base_points]
    refine ⟨by decide, ?_⟩
    simpa [hv, hne, hne.symm] using singleton_row 0 (g : V)
  · change g < 390 ∧ TracksD _ (g : V) ((points (Check.base g)).erase (g : V))
    rw [base_points]
    refine ⟨hlt, ?_⟩
    simpa [hv, hne, hne.symm, Finset.erase_insert_of_ne] using singleton_row (g : V) 0

#print axioms base_points
#print axioms base_ok

end Mod390.Rows
