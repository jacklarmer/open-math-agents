import CapacityIff
import Capacity

namespace Mod330
open Finset

/-- Each mod-3 residue can contain at most six points of a bad nine-set.
Seven centered choices there would force a fiber overflow. -/
theorem bad_mod_three_bound {A : Finset V} (hA : Bad A) (r : ℕ) :
    (A.filter fun x => x.val % 3 = r).card ≤ 6 := by
  by_contra! h
  exact hA.2.2.2.2 (violation_collision (Mod330Capacity.prefix_overflow_330 A A 3 r 6
    hA.1 (fun _ hx => hx) (by decide) (by decide) h (by decide)))

theorem bad_three_outsiders {A : Finset V} (hA : Bad A) :
    3 ≤ (A.filter fun x => x.val % 3 ≠ 0).card := by
  have hcap := bad_mod_three_bound hA 0
  have hsum := A.card_filter_add_card_filter_not (fun x => x.val % 3 = 0)
  have eqf : (A.filter (fun x => ¬ x.val % 3 = 0)) =
      A.filter (fun x => x.val % 3 ≠ 0) := by ext; simp
  rw [eqf,hA.1] at hsum
  omega

theorem exists_three_outsiders {A : Finset V} (hA : Bad A) :
    ∃ U ⊆ A.filter (fun x => x.val % 3 ≠ 0), U.card = 3 :=
  exists_subset_card_eq (bad_three_outsiders hA)

#print axioms bad_mod_three_bound
#print axioms bad_three_outsiders
#print axioms exists_three_outsiders
end Mod330
