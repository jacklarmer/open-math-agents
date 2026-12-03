import AxisRows
import AxisCover

namespace Mod330.AxisProfiles

theorem exists_witness {l : List ℕ} (hl : l ∈ pool.sublistsLen 7) :
    ∃ w : Witness, w.Valid ∧ (profile l &&& w.support) = w.support := by
  have h := List.all_eq_true.mp verified_cover l hl
  obtain ⟨w, hw, test⟩ := List.any_eq_true.mp h
  exact ⟨w, rowTest_sound (List.all_eq_true.mp verified_rows w hw), beq_iff_eq.mp test⟩

#print axioms exists_witness
end Mod330.AxisProfiles
