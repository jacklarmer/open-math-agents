import Mathlib

/-! Odd common divisors of two shifted simple prime factors in a unitary-perfect balance. -/

namespace E1052Collision

open Finset

/-- With squarefree simple support disjoint from the core, every odd common
divisor of two different shifts must occur twice inside the core. -/
theorem odd_common_divisor_sq_dvd_core {a c u p r D : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (balance : u*(∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S, q))
    (hp : p ∈ S) (hr : r ∈ S) (hne : p ≠ r)
    (hD2 : D.Coprime 2) (hpD : D ∣ 1+p) (hrD : D ∣ 1+r) : D^2 ∣ c := by
  have hr' : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hne.symm, hr⟩
  have hprod : D^2 ∣ ∏ q ∈ S, (1+q) := by
    rw [← Finset.mul_prod_erase S (fun q ↦ 1+q) hp,
      ← Finset.mul_prod_erase (S.erase p) (fun q ↦ 1+q) hr', ← mul_assoc, pow_two]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hpD hrD) _
  have hfull : D^2 ∣ (2*(2^a*c))*(∏ q ∈ S, q) := by
    rw [← balance]
    exact dvd_mul_of_dvd_right hprod _
  have hstrip : D^2 ∣ c*(∏ q ∈ S, q) := by
    apply ((hD2.pow_left 2).pow_right (a+1)).dvd_of_dvd_mul_left
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hfull
  have hcop : D.Coprime (∏ q ∈ S, q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hprime, hb⟩ := hS q hq
    apply Nat.Coprime.symm
    apply hprime.coprime_iff_not_dvd.mpr
    intro hqD
    have hqq : q*q ∣ q*(c*(∏ t ∈ S.erase q, t)) := by
      have h := (pow_dvd_pow_of_dvd hqD 2).trans hstrip
      rw [← Finset.mul_prod_erase S (fun t ↦ t) hq] at h
      simpa only [pow_two, mul_left_comm] using h
    have hqdiv := Nat.dvd_of_mul_dvd_mul_left hprime.pos hqq
    rcases hprime.dvd_mul.mp hqdiv with hqc | hqt
    · exact hb (dvd_mul_of_dvd_right hqc _)
    · have hrest : q.Coprime (∏ t ∈ S.erase q, t) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro t ht
        obtain ⟨htq, htS⟩ := Finset.mem_erase.mp ht
        exact (Nat.coprime_primes hprime (hS t htS).1).mpr htq.symm
      exact hprime.not_dvd_one (by simpa [hrest.gcd_eq_one] using Nat.dvd_gcd dvd_rfl hqt)
  exact (hcop.pow_left 2).dvd_of_dvd_mul_right hstrip

/-- The odd part of the gcd of the shifts has square dividing the fixed core. -/
theorem odd_gcd_shifts_sq_dvd_core {a c u p r : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (balance : u*(∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S, q))
    (hp : p ∈ S) (hr : r ∈ S) (hne : p ≠ r) :
    (ordCompl[2] ((1+p).gcd (1+r)))^2 ∣ c := by
  have hg : (1+p).gcd (1+r) ≠ 0 := by simp
  have hd := Nat.ordCompl_dvd ((1+p).gcd (1+r)) 2
  exact odd_common_divisor_sq_dvd_core hS balance hp hr hne
    (Nat.coprime_ordCompl Nat.prime_two hg).symm
    (hd.trans (Nat.gcd_dvd_left _ _)) (hd.trans (Nat.gcd_dvd_right _ _))

/-- For any odd prime whose square does not divide the core, at most one
support prime has shift divisible by it. -/
theorem unique_shift_of_prime_sq_not_dvd {a c u p r q : ℕ} {S : Finset ℕ}
    (hS : ∀ l ∈ S, l.Prime ∧ ¬l ∣ 2^a*c)
    (balance : u*(∏ l ∈ S, (1+l)) = (2*(2^a*c))*(∏ l ∈ S, l))
    (hq : q.Prime) (hq2 : q ≠ 2) (hqc : ¬q^2 ∣ c)
    (hp : p ∈ S) (hr : r ∈ S) (hqp : q ∣ 1+p) (hqr : q ∣ 1+r) : p = r := by
  by_contra hne
  exact hqc (odd_common_divisor_sq_dvd_core hS balance hp hr hne
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2) hqp hqr)

end E1052Collision

#print axioms E1052Collision.odd_common_divisor_sq_dvd_core
#print axioms E1052Collision.odd_gcd_shifts_sq_dvd_core
#print axioms E1052Collision.unique_shift_of_prime_sq_not_dvd
