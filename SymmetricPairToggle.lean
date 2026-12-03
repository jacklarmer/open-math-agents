import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace TauSearch

private theorem card_divisors_two_prime_powers {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) (a b : ℕ) :
    (p ^ a * q ^ b).divisors.card = (a + 1) * (b + 1) := by
  have cop := (Nat.coprime_primes hp hq).mpr hne
  rw [((cop.pow_left a).pow_right b).card_divisors_mul,
      ← ArithmeticFunction.sigma_zero_apply, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow hp,
      ArithmeticFunction.sigma_zero_apply_prime_pow hq]

/-- Multiplying the common cofactor by either prime gives the same normalized divisor count. -/
theorem symmetric_pair_toggle {p q A B : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hB : 2 ≤ B) (hpB : p * B = A + 1) (hqB : q * (B - 1) = A)
    {t : ℕ} (ht : t = p ∨ t = q) :
    ((p ^ (A - 1) * q ^ (B - 2)) * t).divisors.card = t * B * (B - 1) := by
  have hA : 0 < A := hqB ▸ Nat.mul_pos hq.pos (by omega)
  have eA : A - 1 + 1 = A := by omega
  have eB : B - 2 + 1 = B - 1 := by omega
  rcases ht with rfl | rfl
  · rw [Nat.mul_right_comm, ← pow_succ, eA, card_divisors_two_prime_powers hp hq hpq.ne,
        eB, hpB]
  · rw [Nat.mul_assoc, ← pow_succ, eB, card_divisors_two_prime_powers hp hq hpq.ne,
        eA, show B - 1 + 1 = B by omega, ← hqB, Nat.mul_right_comm]

/-- A prime gap dividing the smaller prime minus one supplies the two coefficients. -/
theorem symmetric_pair_toggle_of_gap {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hgap : q - p ∣ p - 1) {t : ℕ} (ht : t = p ∨ t = q) :
    let B := (q - 1) / (q - p)
    let A := q * (B - 1)
    ((p ^ (A - 1) * q ^ (B - 2)) * t).divisors.card = t * B * (B - 1) := by
  obtain ⟨k, hk⟩ := hgap
  have hpos : 0 < q - p := by omega
  have hp2 := hp.two_le
  have hp' : p = (q - p) * k + 1 := by omega
  have hkpos : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hq' : q - 1 = (k + 1) * (q - p) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k]
    omega
  have hB : (q - 1) / (q - p) = k + 1 := by
    rw [hq', Nat.mul_div_cancel _ hpos]
  dsimp only
  apply symmetric_pair_toggle hp hq hpq (by rw [hB]; omega) _ rfl ht
  rw [hB, Nat.add_sub_cancel]
  calc
    p * (k + 1) = p * k + p := by rw [Nat.mul_add, Nat.mul_one]
    _ = p * k + ((q - p) * k + 1) := congrArg (p * k + ·) hp'
    _ = (p + (q - p)) * k + 1 := by rw [Nat.add_mul, Nat.add_assoc]
    _ = q * k + 1 := by rw [show p + (q - p) = q by omega]

end TauSearch

#print axioms TauSearch.symmetric_pair_toggle
#print axioms TauSearch.symmetric_pair_toggle_of_gap
