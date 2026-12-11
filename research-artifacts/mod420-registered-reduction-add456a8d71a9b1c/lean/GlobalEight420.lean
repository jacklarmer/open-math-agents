/- The modulus-390 arguments are by jacklarmer. Their public replay is linked
in the project note on reduction PR 246189 in lefttosolve2/open-math-agents. -/
import Affine420
import Capacity420
import Eight420
import Mathlib.GroupTheory.Index

namespace Mod420

/-- The 256 subsets of the eight nonzero points cannot have distinct sums
inside a proper additive subgroup of the group of order 420. -/
theorem proper_collision {A : Finset V} (hc : A.card = 9) (h0 : 0 ∈ A)
    (hprop : AddSubgroup.closure (A : Set V) ≠ ⊤) : Collision A := by
  classical
  by_contra hn
  have hU := internalUnique_iff_noCollision.mpr hn
  let H := AddSubgroup.closure (A : Set V)
  have hi : 2 ≤ H.index := H.one_lt_index_of_ne_top hprop
  have hp : Nat.card H * H.index = 420 := H.card_mul_index.trans (Nat.card_zmod 420)
  have hbound : Nat.card H * 2 ≤ 420 := (Nat.mul_le_mul_left (Nat.card H) hi).trans_eq hp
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

end Mod420

namespace Mod420

/-- The registered projection-capacity claim, with all zero and generation hypotheses. -/
def RegisteredNine : Prop := ∀ A : Finset V, A.card = 9 → 0 ∈ A →
  AddSubgroup.closure (A : Set V) = ⊤ →
  (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) → OverCapacity A

/-- Sizes of all sets with pairwise nonunit differences and no centered collision. -/
def globalSizes : Set ℕ := {n | ∃ A : Finset V, A.card = n ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) ∧ ¬ Collision A}

/-- Translation places one point at zero. The registered claim applies when
the translated set generates. Otherwise a proper subgroup has at most 210
elements, insufficient for the 256 centered subset sums at zero. -/
theorem any_nine_collision (registered : RegisteredNine) {B : Finset V}
    (hcard : B.card = 9) (pair : ∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y-x)) : Collision B := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  let e := affineEquiv 1 a
  let C := B.map e.toEmbedding
  have sizeC : C.card = 9 := by simpa only [C, Finset.card_map] using hcard
  have zeroC : 0 ∈ C := Finset.mem_map.mpr ⟨a,ha,by
    change (1 : V) * (a-a) = 0
    simp⟩
  have hC : Collision C := by
    by_cases gen : AddSubgroup.closure (C : Set V) = ⊤
    · apply collision_of_overCapacity (registered C sizeC zeroC gen ?_)
      intro x hx y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hy
      have cancel : e t - e s = t-s := by
        change (1 : V)*(t-a)-1*(s-a)=t-s
        ring
      change ¬ IsUnit (e t-e s)
      rw [cancel]
      exact pair s hs t ht
    · exact proper_collision sizeC zeroC gen
  exact (collision_affine 1 a B).mp hC

/-- The sharp maximum has no distinguished anchor, prescribed residue class,
or generation assumption. -/
theorem global_maximum_of_registered (registered : RegisteredNine) : IsGreatest globalSizes 8 := by
  classical
  constructor
  · obtain ⟨size, _, _, pair, unique⟩ := Eight.generatingExample
    exact ⟨Eight.points, size, pair, internalUnique_iff_noCollision.mp unique⟩
  · rintro n ⟨A,rfl,pair,free⟩
    by_contra! large
    obtain ⟨B,sub,size⟩ := Finset.exists_subset_card_eq (show 9 ≤ A.card by omega)
    have bad := any_nine_collision registered size (fun s hs t ht => pair s (sub hs) t (sub ht))
    obtain ⟨a,ha,S,hS,T,hT,hne,he⟩ := bad
    have erased := Finset.erase_subset_erase a sub
    exact free ⟨a,sub ha,S,hS.trans erased,T,hT.trans erased,hne,he⟩

/-- The normalized projection claim and the unrestricted sharp bound are equivalent. -/
theorem registered_iff_global_maximum : RegisteredNine ↔ IsGreatest globalSizes 8 := by
  refine ⟨global_maximum_of_registered, ?_⟩
  intro maximal A size _ _ pair
  apply overCapacity_of_collision
  by_contra free
  have realized : 9 ∈ globalSizes := ⟨A,size,pair,free⟩
  have bound := maximal.2 realized
  omega

#print axioms any_nine_collision
#print axioms global_maximum_of_registered
#print axioms registered_iff_global_maximum
end Mod420
