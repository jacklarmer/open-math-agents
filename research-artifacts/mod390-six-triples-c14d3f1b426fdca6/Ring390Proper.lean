import Check390Basic
import Mathlib.GroupTheory.Index

namespace Ring390

/-- The 256 subsets of the eight nonzero points cannot have distinct sums
inside a proper additive subgroup of the group of order 390. -/
theorem proper_collision {A : Finset V} (hc : A.card = 9) (h0 : 0 ∈ A)
    (hprop : AddSubgroup.closure (A : Set V) ≠ ⊤) : Collision A := by
  classical
  by_contra hn
  have hU := internalUnique_iff_noCollision.mpr hn
  let H := AddSubgroup.closure (A : Set V)
  have hi : 2 ≤ H.index := H.one_lt_index_of_ne_top hprop
  have hp : Nat.card H * H.index = 390 := H.card_mul_index.trans (Nat.card_zmod 390)
  have hbound : Nat.card H * 2 ≤ 390 := (Nat.mul_le_mul_left (Nat.card H) hi).trans_eq hp
  let f (S : ↥((A.erase 0).powerset)) : H := ⟨centeredSum 0 S.val, by
    simp only [centeredSum, sub_zero]
    apply H.sum_mem
    intro z hz
    exact AddSubgroup.subset_closure (Finset.mem_erase.mp ((Finset.mem_powerset.mp S.prop) hz)).2⟩
  have hinj : Function.Injective f := by
    intro S T he
    apply Subtype.ext
    exact hU 0 h0 _ (Finset.mem_powerset.mp S.prop) _ (Finset.mem_powerset.mp T.prop)
      (congrArg Subtype.val he)
  have hcount := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Finset.card_powerset, Finset.card_erase_of_mem h0, hc,
    ← Nat.card_eq_fintype_card] at hcount
  omega

#print axioms proper_collision

end Ring390
