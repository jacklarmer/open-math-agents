import Mathlib
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-!
# Hitting progressions at the first two-step boundary

The classical mixed van der Waerden numbers for lengths 2 and k have a parity
break at N = 2k − 1. This file computes the exact extremal cardinality there.

For the classical colouring argument, see section 5.1, printed page 76:
https://www.cs.umd.edu/~gasarch/TOPICS/vdw/othervdwbook.pdf#page=84

Formalization by @jacklarmer. The equivalence `apFree_iff` below is from
@mucoucah's merged Erdős 142 reduction. The definitions and proof use the
formal-conjectures pin 9097e2f90e66 and Lean 4.33.1.
-/

namespace Erdos142Boundary

/-- Every positive-step k-term progression inside [1, 2k−1] meets H. -/
def Hits (k : ℕ) (H : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → a + (k - 1) * d ≤ 2 * k - 1 →
    ∃ i < k, a + i * d ∈ H

lemma step_cases {k a d : ℕ} (hk : 2 ≤ k) (ha : 0 < a) (hd : 0 < d)
    (hb : a + (k - 1) * d ≤ 2 * k - 1) :
    (d = 1 ∧ a ≤ k) ∨ (d = 2 ∧ a = 1) := by
  have small : d ≤ 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (k - 1) h
    omega
  interval_cases d <;> simp_all <;> omega

theorem singleton_hits_iff {k x : ℕ} (hk : 2 ≤ k) :
    Hits k {x} ↔ x = k ∧ Odd k := by
  constructor
  · intro h
    obtain ⟨i, hi, hi'⟩ := h 1 1 (by decide) (by decide) (by omega)
    obtain ⟨j, hj, hj'⟩ := h k 1 (by omega) (by decide) (by omega)
    obtain ⟨t, ht, ht'⟩ := h 1 2 (by decide) (by decide) (by omega)
    simp only [Finset.mem_singleton, mul_one] at hi' hj' ht'
    exact ⟨by omega, t, by omega⟩
  · rintro ⟨rfl, t, ht⟩ a d ha hd hb
    rcases step_cases hk ha hd hb with ⟨rfl, hak⟩ | ⟨rfl, rfl⟩
    · exact ⟨x - a, by omega, by simp; omega⟩
    · exact ⟨t, by omega, by simp; omega⟩

theorem pair_hits {k : ℕ} (hk : 2 ≤ k) : Hits k {1, k} := by
  intro a d ha hd hb
  rcases step_cases hk ha hd hb with ⟨rfl, hak⟩ | ⟨rfl, rfl⟩
  · exact ⟨k - a, by omega, by simp; omega⟩
  · exact ⟨0, by omega, by simp⟩

-- Bridge between the project's set predicate and its positive-step formulation.
-- This lemma is from @mucoucah's merged Erdos142.erdos_142.variants.lower.R3.
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma free_iff_hits_complement {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 (2 * k - 1)) :
    (S : Set ℕ).IsAPOfLengthFree k ↔ Hits k (Finset.Icc 1 (2 * k - 1) \ S) := by
  rw [apFree_iff (by omega)]
  constructor
  · intro hfree a d ha hd hb
    by_contra! h
    apply hfree
    refine ⟨a, d, hd, fun i hi => ?_⟩
    have hmul := Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)
    have hx : a + i * d ∈ Finset.Icc 1 (2 * k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    by_contra hn
    exact h i hi (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
  · rintro hh ⟨a, d, hd, hm⟩
    have fa := hS (hm 0 (by omega))
    simp only [zero_mul, add_zero, Finset.mem_Icc] at fa
    have la := Finset.mem_Icc.mp (hS (hm (k-1) (by omega)))
    obtain ⟨i, hi, hit⟩ := hh a d fa.1 hd la.2
    exact (Finset.mem_sdiff.mp hit).2 (hm i hi)

private lemma min_card_hits {k : ℕ} (hk : 2 ≤ k) {T : Finset ℕ} (ht : Hits k T) :
    (if Odd k then 1 else 2) ≤ T.card := by
  have nonempty : T.Nonempty := by
    obtain ⟨i, _, hi⟩ := ht 1 1 (by decide) (by decide) (by omega)
    exact ⟨_, hi⟩
  have hpos := Finset.card_pos.mpr nonempty
  split_ifs with ho
  · omega
  · by_contra! h
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
    rw [hx] at ht
    exact ho ((singleton_hits_iff hk).mp ht).2

/-- The exact extremal size at the first interval allowing a k-progression of step two. -/
theorem maxCard_boundary {k : ℕ} (hk : 2 ≤ k) :
    Set.IsAPOfLengthFree.maxCard k (2 * k - 1) =
      (2 * k - 1) - (if Odd k then 1 else 2) := by
  classical
  let U := Finset.Icc 1 (2 * k - 1)
  let H : Finset ℕ := if Odd k then {k} else {1, k}
  have hcard : U.card = 2 * k - 1 := by simp [U, Nat.card_Icc]
  have hks : k ∈ U := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hos : 1 ∈ U := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hH : H ⊆ U := by
    intro x hx
    by_cases hodd : Odd k
    · simp only [H, if_pos hodd, Finset.mem_singleton] at hx
      exact hx ▸ hks
    · simp only [H, if_neg hodd, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hos
      · exact hks
  have hh : Hits k H := by
    by_cases hodd : Odd k
    · simpa only [H, if_pos hodd] using (singleton_hits_iff hk).mpr ⟨rfl, hodd⟩
    · simpa only [H, if_neg hodd] using pair_hits hk
  have hsize : H.card = (if Odd k then 1 else 2) := by
    by_cases hodd : Odd k <;> simp [H, hodd, (show 1 ≠ k by omega)]
  unfold Set.IsAPOfLengthFree.maxCard
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨U \ H, Finset.sdiff_subset, ?_, ?_⟩
    · apply (free_iff_hits_complement hk Finset.sdiff_subset).mpr
      change Hits k (U \ (U \ H))
      have recover : U \ (U \ H) = H := by
        ext x
        simp only [Finset.mem_sdiff]
        by_cases hx : x ∈ H
        · simp [hx, hH hx]
        · simp [hx]
      simpa only [recover] using hh
    · rw [Finset.card_sdiff_of_subset hH, hcard, hsize]
  · rintro m ⟨S, hS, hfree, rfl⟩
    have h := min_card_hits hk ((free_iff_hits_complement hk hS).mp hfree)
    change (if Odd k then 1 else 2) ≤ (U \ S).card at h
    rw [Finset.card_sdiff_of_subset hS, hcard] at h
    have hle := Finset.card_le_card hS
    change S.card ≤ U.card at hle
    rw [hcard] at hle
    omega

end Erdos142Boundary
