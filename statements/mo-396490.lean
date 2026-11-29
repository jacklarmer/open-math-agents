import Mathlib

/-!
# Uniform distribution of log(log((n!)!)) modulo one

Source: https://mathoverflow.net/questions/396490
Credit: @jacklarmer

Christopher D. Long asks whether the fractional parts of the two natural logarithms of
the iterated factorial are uniformly distributed. We write out the interval-frequency
definition of IsEquidistributedModuloOne from the Formal Conjectures library.
Starting the range at zero changes at most two values where the classical expression is
undefined, which has no effect on limiting frequencies. The two factorials are nested.
-/

namespace OMA.S_mo_396490

noncomputable def phase (n : ℕ) : ℝ :=
  Real.log (Real.log ((n.factorial.factorial : ℕ) : ℝ))

theorem main : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Filter.Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun n => Int.fract (phase n) ∈ Set.Icc a b).card : ℝ) / N)
      Filter.atTop (nhds (b - a)) := by
  sorry

end OMA.S_mo_396490
