import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R1

/-! Even-indexed two-point Liouville cancellation at every shift implies unfiltered
cancellation, by doubling both the index and the shift. -/

open Filter Topology ArithmeticFunction

namespace ChowlaEven

-- Reindexing lemma adapted from @yy5652-hash, LTS board note 1229912.
private theorem even_sum (M : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ (Finset.Icc 1 (2*M)).filter Even, f n) = ∑ m ∈ Finset.Icc 1 M, f (2*m) := by
  symm
  refine Finset.sum_bij (fun m _ => 2*m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨m, by omega⟩⟩
  · intro a _ b _ h
    change 2*a = 2*b at h
    omega
  · intro n hn
    obtain ⟨h, ⟨m, hm⟩⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp h
    exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private theorem dilate (M b : ℕ) :
    (∑ n ∈ (Finset.Icc 1 (2*M)).filter Even, (liouville n * liouville (n+2*b) : ℝ) / n) =
      (1/2 : ℝ) * ∑ m ∈ Finset.Icc 1 M, (liouville m * liouville (m+b) : ℝ) / m := by
  rw [even_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Nat.mul_add, liouville_apply_mul, liouville_apply_mul]
  have h2 : liouville 2 = -1 := by decide +kernel
  rw [h2]
  push_cast
  ring

/-- Even-index cancellation at every shift alone forces the unfiltered parent theorem. -/
theorem parent_of_even
    (h : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R1.H1) :
    type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point := by
  intro b hb
  have double : Tendsto (fun M : ℕ => 2*M) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with m hm
    omega
  have even := (h (2*b) (by omega)).comp double
  have decay : Tendsto (fun M : ℕ => Real.log 2 / Real.log (M : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have ratio := (tendsto_const_nhds (x := (1:ℝ))).add decay
  have final := ((tendsto_const_nhds (x := (2:ℝ))).mul even).mul ratio
  simp only [mul_zero, zero_mul] at final
  refine final.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with M hM
  have hm : 1 < (M:ℝ) := by exact_mod_cast (show 1<M by omega)
  have lm : Real.log (M:ℝ) ≠ 0 := ne_of_gt (Real.log_pos hm)
  have l2 : Real.log 2 + Real.log (M:ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, dilate, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (M:ℝ) ≠ 0)]
  field_simp [lm, l2]
  ring

/-- Cancellation on the odd indices follows from cancellation on the even ones. -/
theorem odd_of_even
    (h : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R1.H1) :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R1.H2 := by
  intro b hb
  have sub := (parent_of_even h b hb).sub (h b hb)
  simp only [sub_zero] at sub
  refine sub.congr fun M => ?_
  rw [← sub_div]
  congr 1
  exact sub_eq_of_eq_add' (Finset.sum_filter_add_sum_filter_not ..).symm

end ChowlaEven

#print axioms ChowlaEven.parent_of_even
#print axioms ChowlaEven.odd_of_even
