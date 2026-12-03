import AxisData

namespace Mod330.AxisProfiles

def rowTest (w : Witness) : Bool :=
  decide (w.center ∈ decode w.support) && decide (w.parts.card = 4) &&
  [w.p,w.q,w.r,w.s].all (fun m =>
    decide (decode m ⊆ (decode w.support).erase w.center) &&
    decide (subsetSum w.center (decode m) = w.residue))

theorem rowTest_sound {w : Witness} (h : rowTest w = true) : w.Valid := by
  simp only [rowTest, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro S hs
  have good (m) (hm : m ∈ [w.p,w.q,w.r,w.s]) := List.all_eq_true.mp h.2 m hm
  simp only [Witness.parts, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  all_goals
    first
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.p (by simp)
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.q (by simp)
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.r (by simp)
    | simpa only [Bool.and_eq_true, decide_eq_true_eq] using good w.s (by simp)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem verified_rows : witnesses.all rowTest = true := by decide +kernel


#print axioms verified_rows
end Mod330.AxisProfiles
