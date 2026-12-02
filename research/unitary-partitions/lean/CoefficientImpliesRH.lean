import CoefficientZeroFree
import RealAxisRH

namespace UnitaryPartition

/-- A near-quarter-power error bound for the registered unrestricted sequence implies RH. -/
theorem first_error_implies_rh {B : ℝ} (hB : 0 < B)
    (h : QuarterError OMA.S_oeis_a301981.a B) : RiemannHypothesis :=
  rh_of_nonreal_right_free (first_error_implies_zero_free hB h)

/-- The distinct-color sequence alone also suffices. -/
theorem second_error_implies_rh {B : ℝ} (hB : 0 < B)
    (h : QuarterError OMA.S_oeis_a301982.a B) : RiemannHypothesis :=
  rh_of_nonreal_right_free (second_error_implies_zero_free hB h)

#print axioms first_error_implies_rh
#print axioms second_error_implies_rh
end UnitaryPartition
