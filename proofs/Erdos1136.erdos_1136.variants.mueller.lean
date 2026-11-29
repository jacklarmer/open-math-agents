import FormalConjectures.ErdosProblems.«1136»

/-! Shorter proof of `Erdos1136.erdos_1136.variants.mueller`. -/

open Erdos1136 Filter Topology

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.mueller := by
  classical
  have hmem (n : ℕ) : n ∈ muellerSet ↔ ∃ i t : ℕ, n = 2 ^ i * (4 * t + 3) := by
    refine exists_congr fun i => ?_
    have : 0 < 2 ^ i := by positivity
    rw [pow_add, Nat.ModEq]; generalize 2 ^ i = p at *
    rw [Nat.mod_eq_of_lt (by omega : 3 * p < p * 2 ^ 2)]
    norm_num
    exact ⟨fun h => ⟨n / (p * 4), by have := Nat.mod_add_div n (p * 4); rw [h] at this; nlinarith⟩,
      fun ⟨t, h⟩ => by
        subst h; rw [show p * (4 * t + 3) = 3 * p + p * 4 * t by ring]
        simpa using Nat.mod_eq_of_lt (by omega : 3 * p < p * 4)⟩
  have hn (i t k : ℕ) (ho : Odd t) (ht : 1 < t) : (2 : ℕ) ^ i * t ≠ 2 ^ k := fun h => by
    have := (ho.coprime_two_right.pow_right k).eq_one_of_dvd (h ▸ dvd_mul_left t _); omega
  have hl (i j u v k : ℕ) (hij : i < j) : (2 : ℕ) ^ i * (4 * u + 3) + 2 ^ j * (4 * v + 3) ≠ 2 ^ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [show (2 : ℕ) ^ i * (4 * u + 3) + 2 ^ (i + d + 1) * (4 * v + 3) =
      2 ^ i * (4 * u + 3 + 2 * (2 ^ d * (4 * v + 3))) by ring]
    exact hn i _ k ⟨2 * u + 1 + 2 ^ d * (4 * v + 3), by omega⟩ (by omega)
  refine ⟨fun a ha b hb k => ?_, ?_⟩
  · obtain ⟨i, u, rfl⟩ := (hmem a).1 ha; obtain ⟨j, v, rfl⟩ := (hmem b).1 hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact hl i j u v k h
    · rw [show (2 : ℕ) ^ i * (4 * u + 3) + 2 ^ i * (4 * v + 3) =
        2 ^ (i + 1) * (2 * (u + v + 1) + 1) by ring]
      exact hn (i + 1) _ k ⟨u + v + 1, rfl⟩ (by omega)
    · rw [add_comm]; exact hl j i v u k h
  · let χ (n : ℕ) : ℕ := if n ∈ muellerSet then 1 else 0
    let C (n : ℕ) := ∑ k ∈ Finset.range n, χ k
    have Csucc (n : ℕ) : C (n+1) = C n + χ n := Finset.sum_range_succ χ n
    have hev (n : ℕ) : 2 * n ∈ muellerSet ↔ n ∈ muellerSet := by
      rw [hmem, hmem]
      refine ⟨fun ⟨i, t, hi⟩ => ?_, fun ⟨i, t, hi⟩ => ⟨i + 1, t, by rw [hi]; ring⟩⟩
      cases i with
      | zero => simp at hi; omega
      | succ i => exact ⟨i, t, by rw [pow_succ] at hi; linarith⟩
    have hod (n : ℕ) : 2 * n + 1 ∈ muellerSet ↔ n % 2 = 1 := by
      rw [hmem]; refine ⟨fun ⟨i, t, hi⟩ => ?_, fun h => ⟨0, n / 2, by simp; omega⟩⟩
      cases i with
      | zero => simp at hi; omega
      | succ i => rw [pow_succ', mul_assoc] at hi; omega
    have hdbl (n : ℕ) : C (2 * n) = C n + n / 2 := by
      induction n with
      | zero => simp [C]
      | succ n ih =>
        have h1 : χ (2 * n) = χ n := by simp [χ, hev]
        have h2 : χ (2 * n + 1) = n % 2 := by simp [χ, hod]; split <;> omega
        rw [show 2*(n+1) = 2*n+1+1 by omega, Csucc (2*n+1), Csucc (2*n), ih, h1, h2, Csucc n]
        omega
    let T (n : ℕ) : ℤ := 2 * C n - n
    have hrec (n : ℕ) : |T n| ≤ |T (n / 2)| + 2 := by
      have := abs_sub_abs_le_abs_sub (T n) (T (n / 2))
      have : |T n - T (n / 2)| ≤ 2 := abs_le.2 (by
        have := hdbl (n / 2); have := Csucc (2 * (n / 2))
        have : χ (2 * (n / 2)) ≤ 1 := by dsimp [χ]; split <;> omega
        rcases (by omega : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1) with e | e <;>
          have := congrArg C e <;> simp only [T] <;> omega)
      linarith
    have hT (n : ℕ) : (|T n| : ℝ) ≤ 8 * Real.sqrt n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rcases n.eq_zero_or_pos with rfl | hn
        · simp [T, C]
        have := ih _ (Nat.div_lt_self hn one_lt_two)
        have h2 : (|T n| : ℝ) ≤ |(T (n / 2) : ℝ)| + 2 := by exact_mod_cast hrec n
        have h3 : (2 : ℝ) * (n / 2 : ℕ) ≤ n := mod_cast Nat.mul_div_le n 2
        have hs : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (mod_cast hn)
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
          Real.sq_sqrt (Nat.cast_nonneg (n / 2) : (0 : ℝ) ≤ (n / 2 : ℕ)),
          Real.sqrt_nonneg ((n / 2 : ℕ) : ℝ)]
    have hcnt (n : ℕ) : (muellerSet ∩ Set.Iio n).ncard = C n := by
      rw [show muellerSet ∩ Set.Iio n = ↑((Finset.range n).filter (· ∈ muellerSet)) by
        ext; simp [and_comm], Set.ncard_coe_finset]
      simp [C, χ]
    simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, hcnt,
      Set.ncard_Iio_nat]
    rw [tendsto_iff_dist_tendsto_zero]; simp only [Real.dist_eq]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 4)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hden : (0 : ℝ) < 2 * n := by positivity
    rw [show (C n : ℝ) / n - 1 / 2 = T n / (2 * n) by simp only [T]; push_cast; field_simp,
      abs_div, abs_of_pos hden]
    exact (div_le_div_of_nonneg_right (hT n) hden.le).trans_eq <|
      (div_eq_div_iff hden.ne' (Real.sqrt_pos_of_pos hnp).ne').mpr
        (by nlinarith only [Real.sq_sqrt hnp.le])
