import PowerRigidity
import PerturbedSaddle
import CoefficientHelpers
import FirstRadial
import SecondRadial
import RadialRegularity
import UnitaryMellin
import MellinDouble
import ZetaObstruction
import ZetaFactors

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace UnitaryPartition
open UnitaryPartitions UnitaryRadial

/-- Move an arbitrary nonreal zero to a denominator zero whose numerator does not vanish.
Its real part is at least the midpoint of the starting real part and one. -/
theorem midpoint_obstruction_from {z : ℂ} (hlo : 1/2 < z.re) (hhi : z.re < 1)
    (him : z.im ≠ 0) (hz : riemannZeta z = 0) :
    ∃ s : ℂ, (1 + z.re)/2 ≤ s.re ∧ s.re < 1 ∧ s.im ≠ 0 ∧ riemannZeta (2*s-1) = 0 ∧
      Complex.Gamma s * riemannZeta (s+1) * riemannZeta s * riemannZeta (s-1) ≠ 0 := by
  let w (n : ℕ) : ℂ := 1+(1/2:ℂ)^n*(z-1)
  have h0 : w 0 = z := by simp [w]
  have step (n : ℕ) : w (n+1) = (1+w n)/2 := by simp only [w,pow_succ]; ring
  have strip (n : ℕ) : z.re ≤ (w n).re ∧ (w n).re < 1 ∧ (w n).im ≠ 0 := by
    induction n with
    | zero => simpa only [h0] using And.intro (le_refl z.re) (And.intro hhi him)
    | succ n ih =>
      rw [step]
      simp only [Complex.div_ofNat_re,Complex.add_re,Complex.one_re,
        Complex.div_ofNat_im,Complex.add_im,Complex.one_im,zero_add]
      exact ⟨by linarith [ih.1], by linarith [ih.2.1], div_ne_zero ih.2.2 (by norm_num)⟩
  have geom : Tendsto (fun n : ℕ ↦ (1/2:ℂ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num [norm_div])
  have lim : Tendsto w atTop (𝓝 1) := by simpa [w] using (geom.mul_const (z-1)).const_add (1:ℂ)
  have stop : ∃ n : ℕ, riemannZeta (w n) = 0 ∧ riemannZeta (w (n+1)) ≠ 0 := by
    by_contra! h
    have all (n : ℕ) : riemannZeta (w n)=0 := by
      induction n with
      | zero => simpa only [h0] using hz
      | succ n ih => exact h n ih
    obtain ⟨n,hn⟩ := (lim.eventually riemannZeta_eventually_ne_zero_nhds_one).exists
    exact hn (all n)
  obtain ⟨n,hd,hp⟩ := stop
  let s := w (n+1)
  have hr : s.re = (1+(w n).re)/2 := by simp only [s,step,Complex.div_ofNat_re,Complex.add_re,Complex.one_re]
  have he : 2*s-1 = w n := by dsimp only [s]; rw [step]; ring
  have hsr : (1+z.re)/2 ≤ s.re := by linarith [(strip n).1]
  have hs1 : s.re < 1 := (strip (n+1)).2.1
  have hsi : s.im ≠ 0 := (strip (n+1)).2.2
  refine ⟨s,hsr,hs1,hsi,he ▸ hd,?_⟩
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by linarith))
    (riemannZeta_ne_zero_of_one_lt_re ?_)) hp) (zeta_ne_zero_negative_nonreal ?_ ?_)
  · simp only [Complex.add_re,Complex.one_re]; linarith
  · simp only [Complex.sub_re,Complex.one_re]; linarith
  · simpa only [Complex.sub_im,Complex.one_im,sub_zero] using hsi

/-- The near-quarter-power estimate in the original coefficient variable. -/
def QuarterError (a : ℕ → ℕ) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → (fun n : ℕ ↦ Real.log (a n : ℝ) - B*(n:ℝ)^(2/3:ℝ))
    =O[atTop] fun n : ℕ ↦ (n:ℝ)^(1/4+ε)

private theorem radial_at {a : ℕ → ℕ} {B b : ℝ} (hB : 0 < B) (hh : QuarterError a B)
    (hb : 3/4 < b) (ht : b < 1) :
    (fun t : ℝ ↦ (logCoefficientSeries a t : ℂ) - ((4*B^3/27:ℝ):ℂ)/(t:ℂ)^2)
      =O[𝓝[>] 0] fun t : ℝ ↦ t^(-b) := by
  have he := hh (b/3-1/4) (by linarith)
  rw [show (1/4:ℝ)+(b/3-1/4) = b/3 by ring] at he
  have hr : (fun t : ℝ ↦ logCoefficientSeries a t - (4*B^3/27)/t^2)
      =O[𝓝[>] 0] fun t : ℝ ↦ t^(-b) := by
    simpa only [logCoefficientSeries,div_div,neg_mul,show 3*(b/3)=b by ring] using
      (Saddle.discrete_saddle_perturbed hB (show 0 < b/3 by linarith) (by linarith)
        (fun n ↦ Nat.cast_nonneg (a n)) he).2
  simpa only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow] using
    (Complex.isBigO_ofReal_left.mpr hr)

theorem first_error_implies_zero_free {B : ℝ} (hB : 0 < B) (h : QuarterError OMA.S_oeis_a301981.a B)
    (z : ℂ) (hlo : 1/2 < z.re) (hhi : z.re < 1) (him : z.im ≠ 0) : riemannZeta z ≠ 0 := by
  intro hz
  obtain ⟨s,hmid,hs1,hsi,hden,hnum⟩ := midpoint_obstruction_from hlo hhi him hz
  let b : ℝ := (3/4+s.re)/2
  have hq : 3/4 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hbs : b < s.re := by dsimp [b]; linarith
  have err := radial_at hB h hq hb1
  refine incompatible_power_mellin (b:=b) (by linarith)
    (locallyIntegrableOn_log unitarySigma_le_sq) (isBigO_log unitarySigma_le_sq)
    (A:=((4*B^3/27:ℝ):ℂ)) ?_ (fun _ _ hi ↦ analyticAt_zeta_denominator hi)
    (fun _ _ hi ↦ analyticAt_zeta_numerator hi) unitary_mellin_far ⟨s,hbs,hsi,hden,hnum⟩
  apply err.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [logCoefficientSeries,native_minus_log_eq (show 0 < t from ht)]

theorem second_error_implies_zero_free {B : ℝ} (hB : 0 < B) (h : QuarterError OMA.S_oeis_a301982.a B)
    (z : ℂ) (hlo : 1/2 < z.re) (hhi : z.re < 1) (him : z.im ≠ 0) : riemannZeta z ≠ 0 := by
  intro hz
  obtain ⟨s,hmid,hs1,hsi,hden,hnum⟩ := midpoint_obstruction_from hlo hhi him hz
  let b : ℝ := (3/4+s.re)/2
  have hq : 3/4 < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hbs : b < s.re := by dsimp [b]; linarith
  have err := radial_at hB h hq hb1
  refine incompatible_power_mellin (b:=b) (by linarith)
    (locallyIntegrableOn_log_sub_double unitarySigma_le_sq)
    (isBigO_log_sub_double unitarySigma_le_sq) (A:=((4*B^3/27:ℝ):ℂ)) ?_
    (fun _ _ hi ↦ analyticAt_zeta_denominator hi)
    (fun s _ hi ↦ (analyticAt_plus_factor s).mul (analyticAt_zeta_numerator hi))
    (fun s hs ↦ (mellin_sub_double_zeta_far hs (unitary_mellin_far s hs)).2)
    ⟨s,hbs,hsi,hden,mul_ne_zero (plus_factor_ne_zero (by linarith)) hnum⟩
  apply err.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [logCoefficientSeries,native_plus_log_eq (show 0 < t from ht),Complex.ofReal_sub]

#print axioms midpoint_obstruction_from
#print axioms first_error_implies_zero_free
#print axioms second_error_implies_zero_free
end UnitaryPartition
