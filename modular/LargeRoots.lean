import LargeRootArithmetic
import MidRoots
import Pruning

namespace Mod330

/-- A normalized counterexample has an odd anchor of gcd strictly smaller than 33. -/
theorem normalized_gcd_lt_33 {A : Finset V} {g : ℕ} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330) : g < 33 := by
  by_contra! hg
  have hsub : (A.filter fun x => ¬ x.val % 2 = 0) ⊆ A.filter (fun x => x.val % 11 = 0) := by
    intro x hx
    obtain ⟨hx, hodd⟩ := Finset.mem_filter.mp hx
    have ho : x.val % 2 = 1 := by omega
    exact Finset.mem_filter.mpr ⟨hx, odd_large_val_eleven ho (hg.trans (hmin x hx ho))⟩
  have hcard := Finset.card_le_card hsub
  have hcap : (A.filter fun x => x.val % 11 = 0).card ≤ 4 :=
    Pruning.bad_residue_bound hA (11,4) (by decide) 0
  have hsplit := A.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
  have hsize := hA.1
  omega

/-- At middle roots all five available odd residue-class slots are occupied. -/
theorem normalized_mid_root {A : Finset V} {g : ℕ} (hA : Bad A)
    (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330) (hg : 11 ≤ g) :
    MidRootConstraints A := by
  apply mid_root_constraints hA.1 hA.2.1 heven
  · intro x hx ho
    exact odd_mid_val_classes ho (hg.trans (hmin x hx ho))
  · exact Pruning.bad_residue_bound hA (11,4) (by decide) 0
  · exact Pruning.bad_residue_bound hA (15,3) (by decide) 0

end Mod330

#print axioms Mod330.normalized_gcd_lt_33
#print axioms Mod330.normalized_mid_root
