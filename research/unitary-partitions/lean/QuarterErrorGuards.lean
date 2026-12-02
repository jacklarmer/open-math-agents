import CoefficientImpliesRH

open Asymptotics Filter

/-- Exact type guard for the unrestricted registered coefficient sequence. -/
example : ∀ {B : ℝ}, 0 < B →
    (∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ Real.log (_root_.OMA.S_oeis_a301981.a n : ℝ) - B * (n : ℝ) ^ (2 / 3 : ℝ))
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 + ε)) →
    _root_.RiemannHypothesis :=
  @_root_.UnitaryPartition.first_error_implies_rh

/-- Exact type guard for the registered sequence with distinct available parts. -/
example : ∀ {B : ℝ}, 0 < B →
    (∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ Real.log (_root_.OMA.S_oeis_a301982.a n : ℝ) - B * (n : ℝ) ^ (2 / 3 : ℝ))
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 + ε)) →
    _root_.RiemannHypothesis :=
  @_root_.UnitaryPartition.second_error_implies_rh

#print axioms UnitaryPartition.first_error_implies_rh
#print axioms UnitaryPartition.second_error_implies_rh
