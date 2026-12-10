import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace Mod154

abbrev V := ZMod 154

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def InternalUnique (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a,
    centeredSum a S = centeredSum a T → S = T

def sevenWitness : Finset V := {0, 1, 3, 7, 15, 93, 123}

/-- At each of its seven centers, all 64 subsets have different centered sums.
The proof follows the image-cardinality check in the modulus-130 certificate. -/
theorem sevenWitness_size_and_unique : sevenWitness.card = 7 ∧ InternalUnique sevenWitness := by
  set_option maxRecDepth 30000 in
  have cards : ∀ a ∈ sevenWitness,
      ((sevenWitness.erase a).powerset.image (centeredSum a)).card =
        (sevenWitness.erase a).powerset.card := by decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  intro a ha S hS T hT h
  exact (Finset.card_image_iff.mp (cards a ha))
    (Finset.mem_powerset.mpr hS) (Finset.mem_powerset.mpr hT) h

theorem InternalUnique.subset {A B : Finset V} (h : InternalUnique A) (hB : B ⊆ A) :
    InternalUnique B := by
  intro a ha S hS T hT
  exact h a (hB ha) S (hS.trans (Finset.erase_subset_erase a hB)) T
    (hT.trans (Finset.erase_subset_erase a hB))

/-- Nine points already force 256 different sums into 154 residues at one center. -/
theorem cardinal_le_eight {A : Finset V} (hu : InternalUnique A) : A.card ≤ 8 := by
  by_contra! large
  obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq (show 9 ≤ A.card by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have count := Finset.card_le_card_of_injOn (s := (B.erase a).powerset)
    (t := Finset.univ) (centeredSum a) (fun _ _ => Finset.mem_univ _) (by
      intro S hS T hT eq
      exact hu.subset hBA a ha S (Finset.mem_powerset.mp hS) T (Finset.mem_powerset.mp hT) eq)
  rw [Finset.card_powerset, Finset.card_erase_of_mem ha, hB, Finset.card_univ, ZMod.card] at count
  norm_num at count

/-- Reduces the exact maximum to the single eight-point exclusion tested by both scans. -/
theorem maximum_seven_of_no_eight (eight : ∀ B : Finset V, B.card = 8 → ¬ InternalUnique B) :
    IsGreatest {n : ℕ | ∃ A : Finset V, A.card = n ∧ InternalUnique A} 7 := by
  refine ⟨⟨sevenWitness, sevenWitness_size_and_unique⟩, ?_⟩
  rintro n ⟨A,rfl,hA⟩
  by_contra! large
  exact eight A (by have := cardinal_le_eight hA; omega) hA

end Mod154

#print axioms Mod154.sevenWitness_size_and_unique
#print axioms Mod154.cardinal_le_eight
#print axioms Mod154.maximum_seven_of_no_eight
