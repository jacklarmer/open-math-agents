import OMAStatements.S_oeis_a236755
import Mathlib

/-!
The affine formula, balanced blocks, and increasing-range construction are
adapted from Ian Qvist's companion proof of OEIS A236754 (PR #26502).
https://github.com/lefttosolve2/open-math-agents/pull/26502
-/

namespace A236755

open OMA.S_oeis_a236755

private theorem traverse_append (xs ys : List ℕ) (x : ℤ) :
    OMA.S_oeis_a236755.traverse (xs ++ ys) x = OMA.S_oeis_a236755.traverse ys (OMA.S_oeis_a236755.traverse xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih _

private theorem affine (cs : List ℕ) :
    ∃ b : ℤ, ∀ x, OMA.S_oeis_a236755.traverse cs x = if cs.length % 2 = 0 then x + b else b - x := by
  induction cs with
  | nil => exact ⟨0, by simp [OMA.S_oeis_a236755.traverse]⟩
  | cons c cs ih =>
      obtain ⟨b, hb⟩ := ih
      by_cases he : cs.length % 2 = 0
      · have ho : (c :: cs).length % 2 ≠ 0 := by simp only [List.length_cons]; omega
        refine ⟨2 * (c : ℤ) + b, fun x => ?_⟩
        rw [OMA.S_oeis_a236755.traverse, hb, if_pos he, if_neg ho]
        ring
      · have ho : (c :: cs).length % 2 = 0 := by simp only [List.length_cons]; omega
        refine ⟨b - 2 * (c : ℤ), fun x => ?_⟩
        rw [OMA.S_oeis_a236755.traverse, hb, if_neg he, if_pos ho]
        ring

private def balanced : ℕ → List ℕ
  | 0 => []
  | k + 1 => balanced k ++ [4 * k, 4 * k + 1, 4 * k + 3, 4 * k + 2]

private theorem balanced_perm (k : ℕ) : (balanced k).Perm (List.range (4 * k)) := by
  induction k with
  | zero => exact List.Perm.nil
  | succ k ih =>
      have he : List.range (4 * (k + 1)) =
          List.range (4 * k) ++ [4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3] := by
        rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]
        simp only [List.range_succ, List.append_assoc]
        rfl
      rw [balanced, he]
      exact ih.append (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ [])))

private theorem traverse_balanced (k : ℕ) (x : ℤ) : OMA.S_oeis_a236755.traverse (balanced k) x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [balanced, traverse_append, ih]
      simp only [OMA.S_oeis_a236755.traverse, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

private theorem traverse_range (k : ℕ) (x : ℤ) :
    OMA.S_oeis_a236755.traverse (List.range (2 * k)) x = x + 2 * (k : ℤ) := by
  induction k with
  | zero => simp [OMA.S_oeis_a236755.traverse]
  | succ k ih =>
      have he : List.range (2 * (k + 1)) =
          List.range (2 * k) ++ [2 * k, 2 * k + 1] := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
        simp only [List.range_succ, List.append_assoc]
        rfl
      rw [he, traverse_append, ih]
      simp only [OMA.S_oeis_a236755.traverse, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring

private theorem traverse_even_mod_four (cs : List ℕ) (x : ℤ) :
    OMA.S_oeis_a236755.traverse cs (2 * x) % 4 = (2 * (x + (cs.sum : ℤ))) % 4 := by
  induction cs generalizing x with
  | nil => simp [OMA.S_oeis_a236755.traverse]
  | cons c cs ih =>
      rw [OMA.S_oeis_a236755.traverse,
        show 2 * (c : ℤ) - 2 * x = 2 * ((c : ℤ) - x) by ring, ih]
      simp only [List.sum_cons, Nat.cast_add]
      rw [show 2 * ((c : ℤ) - x + (cs.sum : ℤ)) =
          2 * (x + ((c : ℤ) + (cs.sum : ℤ))) + 4 * (-x) by ring,
        Int.add_mul_emod_self_left]

private theorem sum_range_next_four (n : ℕ) :
    (List.range (n + 1 + 1 + 1 + 1)).sum = (List.range n).sum + (4 * n + 6) := by
  simp only [List.range_succ, List.sum_append, List.sum_singleton]
  omega

private theorem sum_range_four_two_odd (k : ℕ) : (List.range (4 * k + 2)).sum % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 1 + 1 + 1 + 1 by omega,
        sum_range_next_four]
      omega

private theorem traverse_zero_ne {n : ℕ} {cs : List ℕ} (hn : n % 4 = 2)
    (hp : cs.Perm (List.range n)) : OMA.S_oeis_a236755.traverse cs 0 ≠ 0 := by
  have hs : cs.sum % 2 = 1 := by
    rw [hp.sum_eq, show n = 4 * (n / 4) + 2 by omega]
    exact sum_range_four_two_odd _
  obtain ⟨t, ht⟩ : ∃ t : ℕ, cs.sum = 2 * t + 1 := ⟨cs.sum / 2, by omega⟩
  have hdisp : OMA.S_oeis_a236755.traverse cs 0 % 4 = 2 := by
    calc
      _ = (2 * (cs.sum : ℤ)) % 4 := by simpa using traverse_even_mod_four cs 0
      _ = (2 + 4 * (t : ℤ)) % 4 := by
        apply congrArg (fun a : ℤ => a % 4)
        rw [ht]
        push_cast
        ring
      _ = 2 := by rw [Int.add_mul_emod_self_left]; decide
  intro hz
  rw [hz] at hdisp
  norm_num at hdisp

/-- At the first center of lap `k`, the signed distance is `k * b - 1`. -/
private theorem expands_of_translation (cs : List ℕ) (hlen : 0 < cs.length)
    (b : ℤ) (hb : b ≠ 0)
    (ht : ∀ x : ℤ, OMA.S_oeis_a236755.traverse cs x = x + b) : IsExpanded cs := by
  cases cs with
  | nil => simp at hlen
  | cons c tail =>
    have hlap (k : ℕ) :
        afterLaps (c :: tail) (start (c :: tail)) k = start (c :: tail) + (k : ℤ) * b := by
      induction k with
      | zero => simp [afterLaps]
      | succ k ih =>
        rw [afterLaps, ht, ih, Nat.cast_succ]
        ring
    intro B
    let i : Fin (c :: tail).length := ⟨0, by simp⟩
    refine ⟨B + 2, i, ?_⟩
    change B < (afterLaps (c :: tail) (start (c :: tail)) (B + 2) - (c : ℤ)).natAbs
    rw [hlap]
    let z : ℤ := ((B + 2 : ℕ) : ℤ) * b
    change B < ((c : ℤ) - 1 + z - (c : ℤ)).natAbs
    rw [show (c : ℤ) - 1 + z - (c : ℤ) = z - 1 by ring]
    have hk : 0 ≤ ((B + 2 : ℕ) : ℤ) := by positivity
    have hcast : ((B + 2 : ℕ) : ℤ) = (B : ℤ) + 2 := by omega
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · have hbound : z ≤ -((B + 2 : ℕ) : ℤ) := by
        simpa [z] using mul_le_mul_of_nonneg_left (show b ≤ -1 by omega) hk
      have hrad : -(z - 1) ≤ ((z - 1).natAbs : ℤ) := by
        simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -(z - 1)))
      omega
    · have hbound : ((B + 2 : ℕ) : ℤ) ≤ z := by
        simpa [z] using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ b by omega) hk
      have hrad : z - 1 ≤ ((z - 1).natAbs : ℤ) := Int.le_natAbs
      omega

private theorem all_expand {n : ℕ} {cs : List ℕ} (hn : n % 4 = 2)
    (hp : cs.Perm (List.range n)) : IsExpanded cs := by
  have hnlen : cs.length = n := hp.length_eq.trans List.length_range
  have hlen : cs.length % 2 = 0 := by omega
  obtain ⟨b, hb⟩ := affine cs
  have ht (x : ℤ) : OMA.S_oeis_a236755.traverse cs x = x + b := by
    simpa [hlen] using hb x
  have hb0 : b ≠ 0 := by
    simpa [ht] using traverse_zero_ne hn hp
  exact expands_of_translation cs (by omega) b hb0 ht

end A236755

open A236755 OMA.S_oeis_a236755 in
theorem OMA.solution : type_of% @OMA.S_oeis_a236755.main := by
  classical
  constructor
  · intro n hn
    refine ⟨fun cs hp => all_expand hn hp, ?_⟩
    unfold expandedCount
    rw [List.filter_eq_self.mpr, List.length_permutations, List.length_range]
    intro cs h
    exact decide_eq_true (all_expand hn (List.mem_permutations.mp h))
  · intro n hn h₄
    have h₂ : 2 ∣ n := by omega
    refine ⟨?_, List.range n, List.Perm.refl _, ?_⟩
    · have hm : 4 * (n / 4) = n := by omega
      have hP := balanced_perm (n / 4)
      rw [hm] at hP
      refine ⟨_, hP, 1, by decide, ?_, ?_⟩
      · simpa [hP.length_eq] using (show n % 2 = 0 by omega)
      · simpa only [afterLaps] using traverse_balanced (n / 4) (start (balanced (n / 4)))
    · obtain ⟨k, rfl⟩ := h₂
      apply expands_of_translation (List.range (2 * k)) (by simpa using hn) (2 * (k : ℤ))
      · omega
      · exact traverse_range k
