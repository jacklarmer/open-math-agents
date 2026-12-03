import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Finset

namespace Mod330Capacity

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

/-- A partial coset block certifies the exact overflow in the registered 330-residue leaf.
Only the anchor and the indicated elements of the full nine-point set are needed. -/
theorem overflow_330 (A B : Finset (ZMod 330)) (a : ZMod 330) (d : ℕ)
    (hA : A.card = 9) (ha : a ∈ A) (hd : 0 < d) (hdiv : d ∣ 330)
    (hB : B ⊆ A.erase a) (hsame : ∀ x ∈ B, x.val % d = a.val % d)
    (hnum : d * ((330 / d) / 2 ^ B.card) < 2 ^ (8 - B.card)) :
    ∃ r < d, 330 / d < ((A.erase a).powerset.filter
      (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  let π := ZMod.castHom hdiv (ZMod d)
  have project (z : ZMod 330) : (π z).val = z.val % d := by
    rw [show π z = (z.val : ZMod d) by rw [ZMod.castHom_apply, ZMod.cast_eq_val]]
    exact ZMod.val_natCast _ _
  have hz (x : ZMod 330) (hx : x ∈ B) : π (x - a) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact ZMod.val_injective d (by simpa only [project] using hsame x hx)
  obtain ⟨r, hr⟩ := overflow_of_zero_block (A.erase a) B hB (fun x => π (x - a))
    hz (330 / d) (by simpa only [ZMod.card, card_erase_of_mem ha, hA] using hnum)
  refine ⟨r.val, r.val_lt, hr.trans_le (card_le_card ?_)⟩
  intro S hS
  obtain ⟨hS, he⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨hS, ?_⟩
  rw [← project, map_sum, he]

/-- A residue-class count on any prefix rules out every nine-element extension
as soon as the numerical capacity test succeeds. -/
theorem prefix_overflow_330 (A U : Finset (ZMod 330)) (d b t : ℕ)
    (hA : A.card = 9) (hU : U ⊆ A) (hd : 0 < d) (hdiv : d ∣ 330)
    (hmany : t < (U.filter (fun x => x.val % d = b)).card)
    (hnum : d * ((330 / d) / 2 ^ t) < 2 ^ (8 - t)) :
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 330 ∧ ∃ r < d,
      330 / d < ((A.erase a).powerset.filter
        (fun S => (∑ x ∈ S, (x - a)).val % d = r)).card := by
  obtain ⟨V, hV, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hmany)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < V.card by omega)
  have sub : V ⊆ A := hV.trans ((filter_subset _ U).trans hU)
  have hclass : ∀ x ∈ V, x.val % d = b := fun x hx => (mem_filter.mp (hV hx)).2
  refine ⟨a, sub ha, d, hd, hdiv, ?_⟩
  exact overflow_330 A (V.erase a) a d hA (sub ha) hd hdiv (erase_subset_erase a sub)
    (fun x hx => (hclass x (mem_erase.mp hx).2).trans (hclass a ha).symm)
    (by simpa only [card_erase_of_mem ha, hcard, Nat.succ_sub_one] using hnum)

#print axioms overflow_330
#print axioms prefix_overflow_330

end Mod330Capacity
