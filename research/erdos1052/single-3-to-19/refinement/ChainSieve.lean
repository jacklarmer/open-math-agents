import ChainPrimes
import BalanceRules

/-! # The five remaining sieve exponents and the next known Fermat obstruction

This extends @adammcarter's exponent-19 sieve. The Cunningham tables give the candidate
factors for the five residual exponents. The additional factor of Fermat number F₂₁
is 4485296422913. All modular identities and all primality certificates are checked here.
-/
namespace E1052Residual

set_option exponentiation.threshold 500

theorem exclude_factors {m : ℕ} {P : Finset ℕ} (R : Rules m P) {d : ℕ}
    (hd : d ∈ ({269,292,347,353,383,2097152} : Finset ℕ)) : ¬ (2^d+1 ∣ 2^m+1) := by
  intro divides
  have g101917 := R.fixed 101917 (by norm_num) (by decide) (by decide) (by decide)
  have g389 := R.step g101917 (by norm_num : Nat.Prime 389) (by decide) (by decide) (by decide)
  have g131 := R.step g101917 (by norm_num : Nat.Prime 131) (by decide) (by decide) (by decide)
  have g13 := R.step g389 (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide)
  have g2851 := R.fixed 2851 (by norm_num) (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · have hdq : 424255915796187428893811 ∣ (2:ℕ)^269+1 := by
      decide
    have hq := R.initial _ prime_424255915796187428893811 (by decide) (by decide) (hdq.trans divides)
    have h := R.step hq (by norm_num : Nat.Prime 83) (by decide) (by decide) (by decide)
    exact absurd (R.unique h g13 (by norm_num : Nat.Prime 7) (by decide) (by decide)
      (by decide) (by decide)) (by decide)
  · have hdq : 19602880710043505617 ∣ (2:ℕ)^292+1 := by
      decide
    have hq := R.initial _ prime_19602880710043505617 (by decide) (by decide) (hdq.trans divides)
    have h := R.step hq (by norm_num : Nat.Prime 29) (by decide) (by decide) (by decide)
    exact absurd (R.unique h g389 (by norm_num : Nat.Prime 5) (by decide) (by decide)
      (by decide) (by decide)) (by decide)
  · have hdq : 95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 ∣ (2:ℕ)^347+1 := by
      decide
    have hq := R.initial _ prime_95562442332919646317117537304253622533190207882011713489066201641121786503686867002917439712921903606443 (by decide) (by decide) (hdq.trans divides)
    exact absurd (R.unique hq g131 (by norm_num : Nat.Prime 11) (by decide) (by decide)
      (by decide) (by decide)) (by decide)
  · have hdq : 3803909572078746837295094051706948091 ∣ (2:ℕ)^353+1 := by
      decide
    have hq := R.initial _ prime_3803909572078746837295094051706948091 (by decide) (by decide) (hdq.trans divides)
    have h := R.step hq (by norm_num : Nat.Prime 419) (by decide) (by decide) (by decide)
    exact absurd (R.unique h g389 (by norm_num : Nat.Prime 5) (by decide) (by decide)
      (by decide) (by decide)) (by decide)
  · have hdq : 1351710731785981752792617 ∣ (2:ℕ)^383+1 := by
      decide
    have hq := R.initial _ prime_1351710731785981752792617 (by decide) (by decide) (hdq.trans divides)
    exact absurd (R.unique hq g131 (by norm_num : Nat.Prime 11) (by decide) (by decide)
      (by decide) (by decide)) (by decide)
  · have hdq : 4485296422913 ∣ (2:ℕ)^2097152+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      reduce_mod_char
    have hq := R.initial _ prime_4485296422913 (by decide) (by decide) (hdq.trans divides)
    have h := R.step hq (by norm_num : Nat.Prime 10487) (by decide) (by decide) (by decide)
    exact absurd (R.unique h g2851 (by norm_num : Nat.Prime 23) (by decide) (by decide)
      (by decide) (by decide)) (by decide)

theorem balance_excludes {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p))
    {d : ℕ} (hd : d ∈ ({269,292,347,353,383,2097152} : Finset ℕ)) :
    ¬ (2^d+1 ∣ 2^m+1) := exclude_factors (rules_of_balance hP E) hd

/-- None of the six forbidden exponents can occur as an odd divisor of the exponent of 2. -/
theorem balance_excludes_residue {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p))
    {d : ℕ} (hd : d ∈ ({269,292,347,353,383,2097152} : Finset ℕ)) : m%(2*d) ≠ d := by
  intro h
  apply balance_excludes hP E hd
  let t := m/(2*d)
  have hm : m = d*(2*t+1) := by
    calc
      m = m%(2*d) + (2*d)*t := (Nat.mod_add_div _ _).symm
      _ = d*(2*t+1) := by rw [h]; ring
  have ho : Odd (2*t+1) := ⟨t, rfl⟩
  rw [hm, pow_mul]
  simpa using (ho.nat_add_dvd_pow_add_pow (x := 2^d) (y := 1))

end E1052Residual

