import Mathlib

/-! # Closure and uniqueness for the odd primes in the exponent-19 balance

These are the specialized forms of the forced-chain rules in @adammcarter's
reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.
-/
namespace E1052Residual

structure Rules (m : ℕ) (P : Finset ℕ) : Prop where
  initial : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2^m+1 → q ∈ P
  fixed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 1+3^19 → q ∈ P
  step : ∀ {p q : ℕ}, p ∈ P → q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ P
  unique : ∀ {p r q : ℕ}, p ∈ P → r ∈ P → q.Prime → q ≠ 2 → q ≠ 3 →
    q ∣ p+1 → q ∣ r+1 → p = r

theorem rules_of_balance {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p)) :
    Rules m P := by
  let A := (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1))
  have odd_free {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
      ¬ q ∣ 2^(m+1)*3^19 := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h))
  have inside {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (hd : q ∣ A) : q ∈ P := by
    change q ∣ (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) at hd
    rw [E] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact (odd_free hq h2 h3 h).elim
    · obtain ⟨p,hp,hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hP p hp).1).mp hqp]
  refine ⟨fun q hq h2 h3 hd => inside hq h2 h3 ((hd.mul_right _).mul_right _),
    fun q hq h2 h3 hd => inside hq h2 h3 ((hd.mul_left _).mul_right _),
    fun {p q} hp hq h2 h3 hd =>
      inside hq h2 h3 ((hd.trans (Finset.dvd_prod_of_mem (fun t => t+1) hp)).mul_left _), ?_⟩
  intro p r q hp hr hq h2 h3 hpq hrq
  by_contra ne
  have hs : ({p,r} : Finset ℕ) ⊆ P := by simpa [Finset.insert_subset_iff] using And.intro hp hr
  have his : (p+1)*(r+1) ∣ ∏ i ∈ P, (i+1) := by
    simpa only [Finset.prod_pair ne] using Finset.prod_dvd_prod_of_subset _ _ (fun i => i+1) hs
  have hsq : q*q ∣ A := ((mul_dvd_mul hpq hrq).trans his).mul_left _
  have hqP := inside hq h2 h3 ((dvd_mul_right q q).trans hsq)
  change q*q ∣ (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) at hsq
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hqP, mul_left_comm] at hsq
  have hd := Nat.dvd_of_mul_dvd_mul_left hq.pos hsq
  rcases hq.dvd_mul.mp hd with h | h
  · exact odd_free hq h2 h3 h
  · obtain ⟨t,ht,hqt⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    exact (Finset.ne_of_mem_erase ht) ((Nat.prime_dvd_prime_iff_eq hq
      (hP t (Finset.mem_of_mem_erase ht)).1).mp hqt).symm

end E1052Residual
