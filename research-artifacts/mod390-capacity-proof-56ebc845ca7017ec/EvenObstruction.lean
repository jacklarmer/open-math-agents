import Mod130Common
import Mathlib.Combinatorics.Pigeonhole

open Finset

namespace Mod130.Parity

/- The zero-block estimate below reuses jacklarmer's modulo-330 proof, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90. -/
private theorem recover_left {α : Type*} [DecidableEq α] {U V B C : Finset α}
    (hu : U ⊆ B) (hv : V ⊆ C) (hd : Disjoint B C) : (U ∪ V) ∩ B = U := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact h
    · exact (disjoint_left.mp hd hx (hv h)).elim
  · exact fun h => ⟨Or.inl h, hu h⟩

/-- Adding any subset of zero-weight elements preserves the fiber. -/
theorem zero_block_fiber {α G : Type*} [DecidableEq α] [AddCommMonoid G] [DecidableEq G]
    (B C : Finset α) (hd : Disjoint B C) (w : α → G) (hz : ∀ x ∈ B, w x = 0) (r : G) :
    2 ^ B.card * (C.powerset.filter (fun S => ∑ x ∈ S, w x = r)).card ≤
      ((B ∪ C).powerset.filter (fun S => ∑ x ∈ S, w x = r)).card := by
  classical
  let F := C.powerset.filter (fun S => ∑ x ∈ S, w x = r)
  have h := card_le_card_of_injOn (s := B.powerset ×ˢ F)
    (t := (B ∪ C).powerset.filter (fun S => ∑ x ∈ S, w x = r))
    (fun uv : Finset α × Finset α => uv.1 ∪ uv.2) (by
      rintro ⟨U, V⟩ huv
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      have subU := mem_powerset.mp hu
      obtain ⟨hvC, hev⟩ := mem_filter.mp hv
      have subV := mem_powerset.mp hvC
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union subU subV), ?_⟩
      rw [sum_union (hd.mono subU subV), sum_eq_zero (fun x hx => hz x (subU hx)), zero_add]
      exact hev) (by
      rintro ⟨U, V⟩ huv ⟨U', V'⟩ hu'v' he
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      obtain ⟨hu', hv'⟩ := mem_product.mp hu'v'
      have hU := mem_powerset.mp hu
      have hV := mem_powerset.mp (mem_filter.mp hv).1
      have hU' := mem_powerset.mp hu'
      have hV' := mem_powerset.mp (mem_filter.mp hv').1
      change U ∪ V = U' ∪ V' at he
      have he' : V ∪ U = V' ∪ U' := by simpa only [union_comm V U, union_comm V' U'] using he
      exact Prod.ext
        ((recover_left hU hV hd).symm.trans ((congrArg (· ∩ B) he).trans (recover_left hU' hV' hd)))
        ((recover_left hV hU hd.symm).symm.trans ((congrArg (· ∩ C) he').trans (recover_left hV' hU' hd.symm))))
  simpa only [card_product, card_powerset, F] using h

/-- If the remaining subsets outnumber the rounded-down capacities,
some projected sum exceeds its prescribed capacity. -/
theorem overflow_of_zero_block {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    [DecidableEq G] [Fintype G] (X B : Finset α) (hB : B ⊆ X)
    (w : α → G) (hz : ∀ x ∈ B, w x = 0) (cap : ℕ)
    (hsize : Fintype.card G * (cap / (2 ^ B.card)) < 2 ^ (X.card - B.card)) :
    ∃ r : G, cap < (X.powerset.filter (fun S => ∑ x ∈ S, w x = r)).card := by
  classical
  let C := X \ B
  have size : (univ : Finset G).card * (cap / 2 ^ B.card) < C.powerset.card := by
    simpa [C, card_sdiff_of_subset hB] using hsize
  obtain ⟨r, _, hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun S : Finset α => ∑ x ∈ S, w x) (fun _ _ => mem_univ _) size
  have hd : Disjoint B C := disjoint_sdiff_self_right
  have hfill : B ∪ C = X := union_sdiff_of_subset hB
  have hb := zero_block_fiber B C hd w hz r
  rw [hfill] at hb
  refine ⟨r, lt_of_lt_of_le ?_ hb⟩
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp hr

private def pi2 : V →+* ZMod 2 := ZMod.castHom (by decide) _
private def pi5 : V →+* ZMod 5 := ZMod.castHom (by decide) _

private theorem pi2_val (x : V) : (pi2 x).val = x.val % 2 := by
  rw [pi2, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

set_option maxRecDepth 4096 in
private theorem fiber_cap : ∀ r : ZMod 5,
    ((univ : Finset V).filter (fun z => pi2 z = 0 ∧ pi5 z = r)).card = 13 := by
  decide +kernel

/-- Every internally unique seven-point set occupies both parity classes.
At a repeated residue modulo five, the centered subsets occur in pairs with
the same reduction modulo five. When every point has one parity, a single
such fiber has just thirteen available residues. -/
theorem mixed {B : Finset V} (hc : B.card = 7) (hu : InternalUnique B) :
    ∃ a ∈ B, ∃ b ∈ B, a.val % 2 ≠ b.val % 2 := by
  classical
  by_contra! same
  have hrange : (univ : Finset (ZMod 5)).card < B.card := by simp [hc]
  obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hrange
    (f := fun x : V => pi5 x) (fun _ _ => mem_univ _)
  have hin : {b} ⊆ B.erase a := singleton_subset_iff.mpr (mem_erase.mpr ⟨hab.symm, hb⟩)
  let w : V → ZMod 5 := fun x => pi5 (x-a)
  have zero : ∀ x ∈ ({b} : Finset V), w x = 0 := by
    simp [w, map_sub, heq]
  have capacity : Fintype.card (ZMod 5) * (13 / 2 ^ ({b} : Finset V).card) <
      2 ^ ((B.erase a).card - ({b} : Finset V).card) := by
    simp [card_erase_of_mem ha, hc]
  obtain ⟨r, hlarge⟩ := overflow_of_zero_block (B.erase a) {b} hin w zero 13 capacity
  let F := (B.erase a).powerset.filter (fun S => ∑ x ∈ S, w x = r)
  have hs (S : Finset V) (h : S ∈ F) : S ⊆ B.erase a := mem_powerset.mp (mem_filter.mp h).1
  have bound := card_le_card_of_injOn (s := F)
    (t := (univ : Finset V).filter (fun z => pi2 z = 0 ∧ pi5 z = r))
    (centeredSum a) (by
      intro S hS
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · simp only [centeredSum, map_sum]
        apply sum_eq_zero
        intro x hx
        rw [map_sub, sub_eq_zero]
        apply ZMod.val_injective 2
        simpa only [pi2_val] using same x (mem_erase.mp (hs S hS hx)).2 a ha
      · simpa only [centeredSum, map_sum, w] using (mem_filter.mp hS).2) (by
      intro S hS T hT he
      exact hu a ha S (hs S hS) T (hs T hT) he)
  rw [fiber_cap] at bound
  exact (Nat.not_lt_of_ge bound) hlarge

theorem exists_odd {B : Finset V} (hc : B.card = 7) (hu : InternalUnique B) :
    ∃ x ∈ B, x.val % 2 = 1 := by
  obtain ⟨a, ha, b, hb, h⟩ := mixed hc hu
  by_cases hodd : a.val % 2 = 1
  · exact ⟨a, ha, hodd⟩
  · exact ⟨b, hb, by omega⟩

#print axioms mixed
#print axioms exists_odd
end Mod130.Parity

