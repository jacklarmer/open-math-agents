import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.Ring

namespace TauSearch

/-- The number of divisors is submultiplicative, even when the inputs share primes. -/
theorem card_divisors_mul_le (m n : ℕ) :
    (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

/-- A cubic divisor estimate gives a finite search bound for fixed-point multipliers. -/
theorem sq_le_of_cubic {t d : ℕ} (ht : 0 < t) (h : t ≤ d * t.divisors.card)
    (hc : t.divisors.card ^ 3 ≤ 64 * t) : t ^ 2 ≤ 64 * d ^ 3 := by
  apply Nat.le_of_mul_le_mul_right (c := t) _ ht
  calc
    t ^ 2 * t = t ^ 3 := by ring
    _ ≤ (d * t.divisors.card) ^ 3 := Nat.pow_le_pow_left h 3
    _ = d ^ 3 * t.divisors.card ^ 3 := mul_pow _ _ _
    _ ≤ d ^ 3 * (64 * t) := Nat.mul_le_mul_left _ hc
    _ = 64 * d ^ 3 * t := by ring

end TauSearch

#print axioms TauSearch.card_divisors_mul_le
#print axioms TauSearch.sq_le_of_cubic
