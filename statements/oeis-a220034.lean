import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Bool.Basic

/-!
# A220034: minima of sorted four-row binary arrays

R. H. Hardin counts distinct output arrays. Rows increase lexicographically from
top to bottom and columns decrease lexicographically from left to right. Each
cell of the output is the minimum of its input value and the values at its
in-bounds west, east, northwest and southeast neighbors.

The ordinary generating function has offset one. Colin Barker conjectured its
form and the recurrence in 2018. Hardin's empirical cubic starts at width six.
The final equality clears its denominator in the integers.

Source: https://oeis.org/A220034
Credit: @jacklarmer
-/

namespace OMA.S_oeis_a220034

abbrev Grid (n : ℕ) := Fin 4 → Fin n → Bool

def Sorted {n : ℕ} (A : Grid n) : Prop :=
  (∀ i k, i ≤ k → List.ofFn (A i) ≤ List.ofFn (A k)) ∧
  (∀ j k, j ≤ k → List.ofFn (fun i => A i k) ≤ List.ofFn (fun i => A i j))

def Near {n : ℕ} (i i' : Fin 4) (j j' : Fin n) : Prop :=
  (i' = i ∧ (j' = j ∨ j'.val + 1 = j.val ∨ j'.val = j.val + 1)) ∨
  (i'.val + 1 = i.val ∧ j'.val + 1 = j.val) ∨
  (i'.val = i.val + 1 ∧ j'.val = j.val + 1)

instance {n : ℕ} (i i' : Fin 4) (j j' : Fin n) : Decidable (Near i i' j j') := by
  unfold Near
  infer_instance

def minArray {n : ℕ} (A : Grid n) (i : Fin 4) (j : Fin n) : Bool :=
  decide (∀ i' : Fin 4, ∀ j' : Fin n, Near i i' j j' → A i' j' = true)

noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun A : Grid n => Sorted A)).image minArray).card

open PowerSeries

theorem main :
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1-X)^4 =
      X * (5 - 12*X + 13*X^2 + 2*X^3 - 12*X^4 + 3*X^5 + 2*X^6 - X^7 + X^8)) ∧
    (∀ n : ℕ, 9 < n →
      (a n : ℤ) = 4*(a (n-1) : ℤ) - 6*(a (n-2) : ℤ) +
        4*(a (n-3) : ℤ) - (a (n-4) : ℤ)) ∧
    ∀ n : ℕ, 5 < n → 6*(a n : ℤ) = (n : ℤ)^3 + 3*(n : ℤ)^2 + 86*(n : ℤ) - 270 := by
  sorry

end OMA.S_oeis_a220034

