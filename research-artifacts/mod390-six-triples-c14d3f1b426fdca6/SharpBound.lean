import Check130Basic
import SixWitness

namespace Mod130

theorem internalUnique_subset {A B : Finset V} (h : InternalUnique B) (hs : A ⊆ B) :
    InternalUnique A := by
  intro a ha S hS T hT
  exact h a (hs ha) S (hS.trans (Finset.erase_subset_erase a hs)) T
    (hT.trans (Finset.erase_subset_erase a hs))

theorem upper_of_no_seven (seven : ∀ B : Finset V, B.card = 7 → ¬ InternalUnique B)
    {A : Finset V} (hA : InternalUnique A) : A.card ≤ 6 := by
  by_contra! large
  obtain ⟨B, hsub, hsize⟩ := Finset.exists_subset_card_eq (show 7 ≤ A.card by omega)
  exact seven B hsize (internalUnique_subset hA hsub)

theorem sharp_of_no_seven (seven : ∀ B : Finset V, B.card = 7 → ¬ InternalUnique B) :
    IsGreatest {n : ℕ | ∃ A : Finset V, A.card = n ∧ InternalUnique A} 6 := by
  refine ⟨⟨sixWitness, sixWitness_size_and_unique⟩, ?_⟩
  rintro n ⟨A, rfl, hA⟩
  exact upper_of_no_seven seven hA

end Mod130
