import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-! A necessary and sufficient base-p digit test for a squared factorial window.
The prime factors of the window product suffice. The proof uses Mathlib's
digit-sum form of Legendre's formula. -/

namespace DigitWindow

def weight (p n : ℕ) : ℕ := (p.digits n).sum

private theorem weight_le {p : ℕ} (hp : p.Prime) (n : ℕ) : weight p n ≤ n := by
  simpa only [weight, Nat.ofDigits_digits] using
    Nat.sum_le_ofDigits (p.digits n) (show 1 ≤ p by have := hp.two_le; omega)

theorem prime_test {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    ((n+k).factorial^2).factorization p ≤ (2*n).factorial.factorization p ↔
      2*k + weight p (2*n) ≤ 2 * weight p (n+k) := by
  have left := Nat.sub_one_mul_factorization_factorial (n:=n+k) hp
  have right := Nat.sub_one_mul_factorization_factorial (n:=2*n) hp
  change (p-1) * _ = n+k - weight p (n+k) at left
  change (p-1) * _ = 2*n - weight p (2*n) at right
  have hL := weight_le hp (n+k)
  have hR := weight_le hp (2*n)
  rw [pow_two, Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply]
  have pos : 0 < p-1 := by have := hp.two_le; omega
  constructor
  · intro h
    have scaled := Nat.mul_le_mul_left (p-1) h
    rw [Nat.mul_add] at scaled
    omega
  · intro h
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add]
    omega

/-- This test uses only the primes dividing one of the k successor integers. -/
theorem factorial_window_iff (n k : ℕ) :
    (n+k).factorial^2 ∣ (2*n).factorial ↔
      ∀ p : ℕ, p.Prime → p ∣ (n+1).ascFactorial k →
        2*k + weight p (2*n) ≤ 2 * weight p (n+k) := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)]
  constructor
  · exact fun h p prime _ => (prime_test prime n k).mp (h p)
  · intro tests p
    by_cases prime : p.Prime
    · by_cases hit : p ∣ (n+1).ascFactorial k
      · exact (prime_test prime n k).mpr (tests p prime hit)
      · have divides : n.factorial ^ 2 ∣ (2*n).factorial := by
          simpa only [pow_two, two_mul] using Nat.factorial_mul_factorial_dvd_factorial_add n n
        have old := ((Nat.factorization_le_iff_dvd (pow_ne_zero _ n.factorial_ne_zero)
          (Nat.factorial_ne_zero _)).mpr divides) p
        have unchanged : (n+k).factorial.factorization p = n.factorial.factorization p := by
          rw [← Nat.factorial_mul_ascFactorial n k, Nat.factorization_mul n.factorial_ne_zero
            (Nat.ascFactorial_pos n k).ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hit,
            Nat.add_zero]
        simpa only [pow_two, Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
          Finsupp.add_apply, unchanged] using old
    · simp only [Nat.factorization_eq_zero_of_not_prime _ prime, le_refl]

end DigitWindow

#print axioms DigitWindow.prime_test
#print axioms DigitWindow.factorial_window_iff
