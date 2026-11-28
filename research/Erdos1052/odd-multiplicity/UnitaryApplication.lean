import CheckedExponentBudget
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace UnitaryMultiplicity

/-- The odd two-adic exponent of a unitary perfect number with unique repeated
odd prime 3 satisfies a multiplicity bound in each of the three specified
cases for the exponent of 3. -/
theorem unitaryPerfect_odd_multiplicity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique_three : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11 ∨ n.factorization 3 = 13 ∨ n.factorization 3 = 19)
    (ha : Odd (padicValNat 2 n)) :
    padicValNat 3 (padicValNat 2 n) + omegaTwo (padicValNat 2 n) ≤
      if n.factorization 3 = 11 then 7 else if n.factorization 3 = 13 then 8 else 13 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro h
      exact hr3 ((unique_three r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3 (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  exact bounded_weight_of_balance ha (fun p hp => (hP p hp).1) (by simp) balance he

end UnitaryMultiplicity
