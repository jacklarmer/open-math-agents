import ShiftedMultiplicity
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace ShiftSeed

/-- For a unitary perfect number with 3 as its unique repeated odd prime,
and exponent eleven at 3, a prime seed restricts the shifted exponent at 2. -/
theorem divisor_seed_weight {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique_three : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (hao : Odd (padicValNat 2 n))
    (hba : b ∣ padicValNat 2 n) (hb : 12 ≤ b) (hq : ((2^b+1)/3).Prime) :
    (padicValNat 2 n).factorization 3 + (b-2).factorization 3 +
      UnitaryMultiplicity.omegaTwo (b-2) ≤ 6 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro h
      exact hr3 ((unique_three r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP,E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3 (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5 := ElevenLeaves.five_in_simple_primes hP (by simp) E
  have hbo : Odd b := by
    obtain ⟨k,hk⟩ := hba
    exact (Nat.odd_mul.mp (hk ▸ hao : Odd (b*k))).1
  have hdiv : 3 ∣ 2^b+1 := by
    have hmod := UnitaryMultiplicity.twoPowOddModThree hbo
    omega
  exact divisor_six_of_balance hao hba hb (Nat.mul_div_cancel' hdiv) hq (fun p hp => (hP p hp).1)
    (by simp) h5 E

/-- The same shifted bound covers the small divisors by direct evaluation. -/
theorem divisor_shift_six {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique_three : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (hao : Odd (padicValNat 2 n))
    (hba : b ∣ padicValNat 2 n) (hb : 5 ≤ b) (hq : ((2^b+1)/3).Prime) :
    (b-2).factorization 3 + UnitaryMultiplicity.omegaTwo (b-2) ≤ 6 := by
  by_cases hbig : 12 ≤ b
  · have h := divisor_seed_weight hn unique_three he hao hba hbig hq
    omega
  · have hlt : b ≤ 11 := by omega
    interval_cases b <;> decide +kernel

end ShiftSeed
