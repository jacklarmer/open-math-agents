import ChainSieve
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-! # Residual sieve for the exponent of 2 in a unitary perfect number

The balance equation is @adammcarter's `kernel_balance`.
-/
namespace E1052Residual

theorem unitary_balance19 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hodd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 19) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
      (∀ p ∈ P, p ∣ n) ∧
      (2^(padicValNat 2 n)+1)*(1+3^19)*(∏ p ∈ P, (p+1)) =
        2^(padicValNat 2 n+1)*3^19*(∏ p ∈ P, p) := by
  rw [← Nat.factorization_def n Nat.prime_two]
  have hn := h.2.ne'
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have h4 : 4 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) h3)
    rw [he]
    decide
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ ({3} : Finset ℕ) → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have pp := Nat.prime_of_mem_primeFactors hp
    have hp0 := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hp1 : ¬ 2 ≤ n.factorization p := fun hh => hp3 (Finset.mem_singleton.mpr
      ((hodd p).mp ⟨pp, hp2, (pp.pow_dvd_iff_le_factorization hn).mpr hh⟩))
    omega
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance h
    (by omega) hs
  have H : (n.primeFactors.erase 2).filter (fun r => r ∈ ({3} : Finset ℕ)) = {3} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨And.right, fun e => by subst r; exact ⟨⟨by decide, h3⟩, rfl⟩⟩
  rw [H, Finset.prod_singleton, Finset.prod_singleton, he] at E
  refine ⟨_, ?_, ?_, E⟩
  · intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr),
      Finset.ne_of_mem_erase hr, fun eq => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr eq)⟩
  · exact fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)

theorem unitary_excludes_residue {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hodd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 19)
    (hd : d ∈ ({269,292,347,353,383,2097152} : Finset ℕ)) :
    padicValNat 2 n % (2*d) ≠ d := by
  obtain ⟨P,hP,_,E⟩ := unitary_balance19 h hodd he
  exact balance_excludes_residue (P := P) (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) E hd

#print axioms unitary_excludes_residue
end E1052Residual
