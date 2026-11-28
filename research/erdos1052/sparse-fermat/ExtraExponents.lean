import FiveChain

/-! # Excluding two further exponent classes for the Fermat prime 65537 -/

namespace E1052Residue

private theorem extra_factor {b c m e : ℕ} (h : c ∣ b^m + 1) (he : e % (2*m) = m) :
    c ∣ b^e + 1 := by
  let j := e / (2*m)
  have hdiv := Nat.mod_add_div e (2*m)
  rw [he] at hdiv
  have hpow : m*(2*j+1) = e := calc
    m*(2*j+1) = m + (2*m)*j := by ring
    _ = e := hdiv
  have hf := Odd.nat_add_dvd_pow_add_pow (b^m) 1 (show Odd (2*j+1) from ⟨j, rfl⟩)
  rw [one_pow, ← pow_mul, hpow] at hf
  exact h.trans hf

private theorem multiple128 {e : ℕ} (he : 32 ∣ e) (h32 : e % (2*32) ≠ 32)
    (h64 : e % (2*64) ≠ 64) : 128 ∣ e := by omega

/-- For an admissible repeated-prime set and a large enough 2-adic exponent,
the exponent of 65537 cannot have 2-adic valuation five or six. -/
theorem sparse_65537_exponent_jump {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (ha : 10 ≤ padicValNat 2 n) (he : 32 ∣ n.factorization 65537) :
    128 ∣ n.factorization 65537 := by
  have hn0 := hn.2.ne'
  have h5 : 5 ∣ n := by
    by_contra hno
    have hsmall := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1.two_adic_le_nine_of_no_five_chain
      hn (fun q hq => ⟨((hS q).1 hq).1, hs q hq⟩) hΛ (N := S) (fun r hr h2 hout => by
        have hp := Nat.prime_of_mem_primeFactors hr
        have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
        have hnot : ¬ 2 ≤ n.factorization r := fun hl =>
          hout ((hS r).2 ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn0).2 hl⟩)
        omega) (fun hf => (hno hf).elim)
    omega
  have he5 := factorization_one_below hn0 (by decide : Nat.Prime 5) (by decide) h5 hS
    (fun q hq => (hs q hq).1) (by decide)
  have h9 : ¬9 ∣ n := fun h => by
    have := (hs 3 ((hS 3).2 ⟨Nat.prime_three, by decide, h⟩)).1
    omega
  by_cases hz : n.factorization 65537 = 0
  · simp [hz]
  have hterm := factor_dvd_balance hn (by norm_num : Nat.Prime 65537)
    (Nat.dvd_of_factorization_pos hz)
  rw [add_comm] at hterm
  have h1409 : ¬ 1409 ∣ n := small_two_mod_three_not_dvd hn h9 he5 hS hs hΛ
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h641 : ¬ 641 ∣ n := small_two_mod_three_not_dvd hn h9 he5 hS hs hΛ
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h32 : ¬ n.factorization 65537 % (2*32) = 32 := fun h => h1409
    ((show Nat.Coprime 1409 2 by decide).dvd_of_dvd_mul_left
      ((extra_factor (show 1409 ∣ 65537^32 + 1 by decide) h).trans hterm))
  have h64 : ¬ n.factorization 65537 % (2*64) = 64 := fun h => h641
    ((show Nat.Coprime 641 2 by decide).dvd_of_dvd_mul_left
      ((extra_factor (show 641 ∣ 65537^64 + 1 by decide) h).trans hterm))
  exact multiple128 he h32 h64

end E1052Residue

#print axioms E1052Residue.sparse_65537_exponent_jump
