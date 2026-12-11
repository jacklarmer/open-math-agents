import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Green21Repeated

open Finset

def coeff : Fin 3 → (ZMod 11)ˣ :=
  ![1, ZMod.unitOfCoprime 5 (by decide), ZMod.unitOfCoprime 7 (by decide)]

def sol : Fin 3 → (ZMod 11)ˣ := ![1, 1, ZMod.unitOfCoprime 7 (by decide)]

set_option maxRecDepth 10000 in
theorem admissible_with_repetition :
    Nat.Prime 11 ∧ 9 < (11 : ℕ) ∧ coeff 0 = 1 ∧
    (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (coeff i : ZMod 11) ≠ 0) ∧
    (∀ m : (ZMod 11)ˣ, 9 < ∑ i : Fin 3, ((m * coeff i : (ZMod 11)ˣ) : ZMod 11).val) ∧
    sol 0 = sol 1 ∧ sol 1 ≠ sol 2 ∧ ∑ i : Fin 3, (coeff i : ZMod 11) * (sol i : ZMod 11) = 0 := by
  decide +kernel

end Green21Repeated

#print axioms Green21Repeated.admissible_with_repetition
