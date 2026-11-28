import Mathlib.Data.Nat.Digits.Defs

/-!
# A202272: every nonempty subset sum of decimal digits occurs as a substring

Jaroslav Krizek proposed the classification in 2012. A subset selects positions,
so two occurrences of the same digit may both be selected. Zero is written as
one digit. The first family in the source is interpreted as a single nonzero
digit followed by zeros, together with zero itself, as indicated by the terms.

Source: https://oeis.org/A202272
Credit: @jacklarmer
-/

namespace OMA.S_oeis_a202272

def numeral (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 10 n).reverse

def Qualifies (ds : List ℕ) : Prop :=
  ∀ u : List ℕ, u.Sublist ds → u ≠ [] → numeral u.sum <:+: ds

theorem main : ∀ n : ℕ, Qualifies (numeral n) ↔
    ((numeral n).filter (· != 0)).length ≤ 1 ∨
      ((((numeral n).filter (· != 0)) = [1, 9] ∨
        ((numeral n).filter (· != 0)) = [9, 1]) ∧ [1, 0] <:+: numeral n) := by
  sorry

end OMA.S_oeis_a202272
