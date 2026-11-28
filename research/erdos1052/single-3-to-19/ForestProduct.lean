import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # A product bound from an injective choice of children -/

namespace Unitary19Forest
open Finset

/-- Multiply the local inequalities along selected edges. The vertices that
are not selected as children contribute only their own weight. -/
theorem product_mul_caps_le {β : Type*} [DecidableEq β] (S D : Finset β)
    (f : β → β) (weight cap : β → ℚ) (hD : D ⊆ S)
    (hchild : ∀ p ∈ D, f p ∈ S) (hinj : Set.InjOn f (↑D : Set β))
    (hw : ∀ q ∈ S, 0 ≤ weight q) (hc : ∀ q ∈ S, 0 ≤ cap q)
    (hedge : ∀ p ∈ D, weight (f p)*cap p ≤ cap (f p))
    (hroot : ∀ q ∈ S \ D.image f, weight q ≤ cap q) :
    (∏ q ∈ S, weight q) * (∏ p ∈ D, cap p) ≤ ∏ q ∈ S, cap q := by
  classical
  have hsub : D.image f ⊆ S := by
    rintro _ h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact hchild p hp
  have he : (∏ q ∈ D.image f, weight q) * (∏ p ∈ D, cap p) ≤ ∏ q ∈ D.image f, cap q := by
    rw [prod_image hinj, prod_image hinj, ← prod_mul_distrib]
    exact prod_le_prod (fun p hp => mul_nonneg (hw _ (hchild p hp)) (hc _ (hD hp))) hedge
  have hr : (∏ q ∈ S \ D.image f, weight q) ≤ ∏ q ∈ S \ D.image f, cap q :=
    prod_le_prod (fun q hq => hw q (mem_sdiff.mp hq).1) hroot
  calc
    _ = (∏ q ∈ S \ D.image f, weight q) * ((∏ q ∈ D.image f, weight q) * ∏ p ∈ D, cap p) := by
      rw [← mul_assoc, prod_sdiff hsub]
    _ ≤ (∏ q ∈ S \ D.image f, cap q) * ∏ q ∈ D.image f, cap q :=
      mul_le_mul hr he (mul_nonneg
        (prod_nonneg (fun _ hq => hw _ (hsub hq))) (prod_nonneg (fun _ hp => hc _ (hD hp))))
        (prod_nonneg (fun _ hq => hc _ (mem_sdiff.mp hq).1))
    _ = _ := prod_sdiff hsub

/-- After cancellation, only the caps of vertices without a selected child
remain. The selected parent caps must be positive for this cancellation. -/
theorem product_le_leaf_caps {β : Type*} [DecidableEq β] (S D : Finset β)
    (f : β → β) (weight cap : β → ℚ) (hD : D ⊆ S)
    (hchild : ∀ p ∈ D, f p ∈ S) (hinj : Set.InjOn f (↑D : Set β))
    (hw : ∀ q ∈ S, 0 ≤ weight q) (hc : ∀ q ∈ S, 0 ≤ cap q)
    (hpos : ∀ p ∈ D, 0 < cap p)
    (hedge : ∀ p ∈ D, weight (f p)*cap p ≤ cap (f p))
    (hroot : ∀ q ∈ S \ D.image f, weight q ≤ cap q) :
    (∏ q ∈ S, weight q) ≤ ∏ q ∈ S \ D, cap q := by
  have h := product_mul_caps_le S D f weight cap hD hchild hinj hw hc hedge hroot
  rw [← prod_sdiff (f:=cap) hD] at h
  exact (le_of_mul_le_mul_right h (prod_pos hpos))

/-- The chain estimate for rational abundancy weights. -/
theorem chain_step {p q : ℚ} (hq : 1 < q) (hp : 2*q-1 ≤ p) :
    ((q+1)/q)*((p+1)/(p-1)) ≤ (q+1)/(q-1) := by
  have hq0 : 0 < q := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hq1 : 0 < q-1 := by linarith
  rw [← mul_div_mul_comm,div_le_div_iff₀ (mul_pos hq0 hp1) hq1]
  nlinarith only [mul_nonneg (show 0 ≤ q+1 by linarith) (sub_nonneg.mpr hp)]

/-- A larger certified first-parent lower bound gives a smaller cap for the leaf. -/
theorem first_parent_step {p q lower : ℚ} (hq : 0 < q) (hl : 1 < lower) (hp : lower ≤ p) :
    ((q+1)/q)*((p+1)/(p-1)) ≤ ((q+1)/q)*((lower+1)/(lower-1)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by linarith : 0 < p-1) (by linarith : 0 < lower-1)]
  nlinarith only [hp]

theorem weight_le_first_parent_cap {q lower : ℚ} (hq : 0 < q) (hl : 1 < lower) :
    (q+1)/q ≤ ((q+1)/q)*((lower+1)/(lower-1)) := by
  have h : 1 ≤ (lower+1)/(lower-1) := by
    apply (le_div_iff₀ (by linarith)).2
    linarith
  simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ (q+1)/q by positivity)

end Unitary19Forest
