import CoefficientZeroFree

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace UnitaryPartition
open UnitaryPartitions UnitaryRadial

private theorem radial_from_exponent {a : ℕ → ℕ} {B δ : ℝ} (hB : 0 < B)
    (hδ : 0 < δ) (hδ' : δ < 2/3)
    (h : (fun n : ℕ ↦ Real.log (a n : ℝ) - B*(n:ℝ)^(2/3:ℝ)) =O[atTop] fun n : ℕ ↦ (n:ℝ)^δ) :
    (fun t : ℝ ↦ (logCoefficientSeries a t : ℂ) - ((4*B^3/27:ℝ):ℂ)/(t:ℂ)^2)
      =O[𝓝[>] 0] fun t : ℝ ↦ t^(-(3*δ)) := by
  have hr : (fun t : ℝ ↦ logCoefficientSeries a t - (4*B^3/27)/t^2)
      =O[𝓝[>] 0] fun t : ℝ ↦ t^(-(3*δ)) := by
    simpa only [logCoefficientSeries,div_div,neg_mul] using
      (Saddle.discrete_saddle_perturbed hB hδ hδ' (fun n ↦ Nat.cast_nonneg (a n)) h).2
  simpa only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow] using
    (Complex.isBigO_ofReal_left.mpr hr)

/-- Any single power bound for A301981 controls how far right a nonreal zero can lie. -/
theorem first_power_bounds_zero {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ' : δ < 2/3)
    (h : (fun n : ℕ ↦ Real.log (OMA.S_oeis_a301981.a n : ℝ) - B*(n:ℝ)^(2/3:ℝ))
      =O[atTop] fun n : ℕ ↦ (n:ℝ)^δ) {z : ℂ}
    (hlo : 1/2 < z.re) (hhi : z.re < 1) (him : z.im ≠ 0) (hz : riemannZeta z = 0) :
    z.re ≤ 6*δ-1 := by
  by_contra! hlt
  obtain ⟨s,hmid,_,hsi,hden,hnum⟩ := midpoint_obstruction_from hlo hhi him hz
  have err := radial_from_exponent hB hδ hδ' h
  refine incompatible_power_mellin (b:=3*δ) (by positivity)
    (locallyIntegrableOn_log unitarySigma_le_sq) (isBigO_log unitarySigma_le_sq)
    (A:=((4*B^3/27:ℝ):ℂ)) ?_ (fun _ _ hi ↦ analyticAt_zeta_denominator hi)
    (fun _ _ hi ↦ analyticAt_zeta_numerator hi) unitary_mellin_far ⟨s,by linarith,hsi,hden,hnum⟩
  apply err.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [logCoefficientSeries,native_minus_log_eq (show 0 < t from ht)]

/-- The same location bound follows from one coefficient power estimate for A301982. -/
theorem second_power_bounds_zero {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ' : δ < 2/3)
    (h : (fun n : ℕ ↦ Real.log (OMA.S_oeis_a301982.a n : ℝ) - B*(n:ℝ)^(2/3:ℝ))
      =O[atTop] fun n : ℕ ↦ (n:ℝ)^δ) {z : ℂ}
    (hlo : 1/2 < z.re) (hhi : z.re < 1) (him : z.im ≠ 0) (hz : riemannZeta z = 0) :
    z.re ≤ 6*δ-1 := by
  by_contra! hlt
  obtain ⟨s,hmid,_,hsi,hden,hnum⟩ := midpoint_obstruction_from hlo hhi him hz
  have err := radial_from_exponent hB hδ hδ' h
  refine incompatible_power_mellin (b:=3*δ) (by positivity)
    (locallyIntegrableOn_log_sub_double unitarySigma_le_sq)
    (isBigO_log_sub_double unitarySigma_le_sq) (A:=((4*B^3/27:ℝ):ℂ)) ?_
    (fun _ _ hi ↦ analyticAt_zeta_denominator hi)
    (fun s _ hi ↦ (analyticAt_plus_factor s).mul (analyticAt_zeta_numerator hi))
    (fun s hs ↦ (mellin_sub_double_zeta_far hs (unitary_mellin_far s hs)).2)
    ⟨s,by linarith,hsi,hden,mul_ne_zero (plus_factor_ne_zero (by linarith)) hnum⟩
  apply err.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [logCoefficientSeries,native_plus_log_eq (show 0 < t from ht),Complex.ofReal_sub]

#print axioms first_power_bounds_zero
#print axioms second_power_bounds_zero
end UnitaryPartition
