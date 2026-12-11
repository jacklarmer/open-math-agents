import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto

/-! A fixed original point can certify a collision after one insertion in any additive
commutative group. This is the subset-sum difference criterion used in the cyclic censuses. -/

namespace SubsetSumInsertion

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def centered (a : G) (S : Finset G) : G := ∑ x ∈ S, (x - a)

def UniqueAt (a : G) (X : Finset G) : Prop :=
  ∀ ⦃S T : Finset G⦄, S ⊆ X → T ⊆ X → centered a S = centered a T → S = T

def Hit (a x : G) (X : Finset G) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, centered a S - centered a T = x - a

omit [AddCommGroup G] in
private theorem split {X S : Finset G} {x : G} (inside : S ⊆ insert x X) :
    S ⊆ X ∨ ∃ T ⊆ X, S = insert x T := by
  have member := mem_powerset.mpr inside
  rw [powerset_insert, mem_union, mem_image] at member
  rcases member with old | ⟨T, hT, eq⟩
  · exact Or.inl (mem_powerset.mp old)
  · exact Or.inr ⟨T, mem_powerset.mp hT, eq.symm⟩

theorem unique_insert_iff {a x : G} {X : Finset G} (fresh : x ∉ X) :
    UniqueAt a (insert x X) ↔ UniqueAt a X ∧ ¬ Hit a x X := by
  have add (T : Finset G) (hT : T ⊆ X) :
      centered a (insert x T) = (x-a) + centered a T :=
    sum_insert (fun h => fresh (hT h))
  constructor
  · intro unique
    refine ⟨fun _ _ hS hT => unique (hS.trans (subset_insert _ _)) (hT.trans (subset_insert _ _)), ?_⟩
    rintro ⟨S, hS, T, hT, hit⟩
    have eq : centered a S = centered a (insert x T) := by
      rw [add T hT, ← hit]
      abel
    have same := unique (hS.trans (subset_insert _ _)) (insert_subset_insert _ hT) eq
    exact fresh (hS (same ▸ mem_insert_self _ _))
  · rintro ⟨old, miss⟩ S T hS hT eq
    have cross {P Q : Finset G} (hP : P ⊆ X) (hQ : Q ⊆ X)
        (equal : centered a P = centered a (insert x Q)) : False := by
      apply miss
      refine ⟨P,hP,Q,hQ,?_⟩
      rw [equal, add Q hQ]
      abel
    rcases split hS with p | ⟨P,p,rfl⟩ <;> rcases split hT with q | ⟨Q,q,rfl⟩
    · exact old p q eq
    · exact (cross p q eq).elim
    · exact (cross q p eq.symm).elim
    · rw [add P p, add Q q] at eq
      rw [old p q (add_left_cancel eq)]

/-- If the old subsets give distinct sums at a, adding x creates a collision there
exactly when x − a is the difference of two of those old sums. -/
theorem collision_at_old_center_iff {A : Finset G} {a x : G} (ha : a ∈ A) (hx : x ∉ A)
    (old : UniqueAt a (A.erase a)) :
    ¬ UniqueAt a ((insert x A).erase a) ↔ Hit a x (A.erase a) := by
  classical
  have ne : x ≠ a := fun h => hx (h ▸ ha)
  have eq : (insert x A).erase a = insert x (A.erase a) := by
    ext y
    simp only [mem_erase, mem_insert]
    constructor
    · rintro ⟨hy, rfl | h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hy,h⟩
    · rintro (rfl | ⟨hy,h⟩)
      · exact ⟨ne, Or.inl rfl⟩
      · exact ⟨hy, Or.inr h⟩
  rw [eq,unique_insert_iff (fun h => hx (mem_of_mem_erase h))]
  tauto

#print axioms unique_insert_iff
#print axioms collision_at_old_center_iff

end SubsetSumInsertion
