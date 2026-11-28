import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-! # The residue in the five-chain case

The factors of the unitary divisor sum attached to distinct prime powers are
disjoint factors in the product giving `2*n`. When 3 and 5 are simple, the
factor attached to 5 already contributes the entire power of 3 on the right.
-/

namespace E1052Residue

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem factor_dvd_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : 1 + p ^ n.factorization p ∣ 2*n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩)

theorem distinct_factors_dvd_balance {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpd : p ∣ n) (hq : q.Prime) (hqd : q ∣ n) (hne : q ≠ p) :
    (1+p^n.factorization p)*(1+q^n.factorization q) ∣ 2*n := by
  let f (r : ℕ) := 1+r^n.factorization r
  have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpd,hn.2.ne'⟩
  have hqm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqd,hn.2.ne'⟩
  rw [← prod_eq_two_mul hn]
  change f p * f q ∣ ∏ r ∈ n.primeFactors, f r
  rw [←Finset.mul_prod_erase _ f hpm]
  exact Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne,hqm⟩))

/-- A prime which occurs just once in the odd part can divide at most one
prime-power factor on the unitary-divisor side of the balance equation. -/
theorem one_source {n l p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hl : l.Prime)
    (hl2 : l ≠ 2) (hsq : ¬ l^2 ∣ n) (hp : p.Prime) (hpd : p ∣ n)
    (hq : q.Prime) (hqd : q ∣ n) (hne : q ≠ p)
    (hsrc : l ∣ 1+p^n.factorization p) : ¬ l ∣ 1+q^n.factorization q := by
  intro hsecond
  have hprod := (Nat.mul_dvd_mul hsrc hsecond).trans
    (distinct_factors_dvd_balance hn hp hpd hq hqd hne)
  have hcop : Nat.Coprime l 2 := hl.coprime_iff_not_dvd.mpr
    (fun h => hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h))
  exact hsq ((hcop.pow_left 2).dvd_of_dvd_mul_left (by simpa [pow_two] using hprod))

/-- No other prime congruent to two mod three may occur to odd exponent. -/
theorem even_of_five_source {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h9 : ¬ 9 ∣ n) (h5 : n.factorization 5 = 1) (hz : z.Prime)
    (hne : z ≠ 5) (hz3 : z%3 = 2) : Even (n.factorization z) := by
  by_contra hodd
  have ho := Nat.not_even_iff_odd.mp hodd
  have hzd : z ∣ n := Nat.dvd_of_factorization_pos (fun he => by simp [he] at ho)
  have h5d : 5 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hdiv := Odd.nat_add_dvd_pow_add_pow z 1 ho
  simp only [one_pow] at hdiv
  have hzterm : 3 ∣ 1 + z^n.factorization z := by
    rw [add_comm]
    exact (show 3 ∣ z+1 by omega).trans hdiv
  exact one_source hn Nat.prime_three (by decide) h9 (by decide : Nat.Prime 5) h5d hz hzd hne
    (by rw [h5]; decide) hzterm

theorem factorization_one_below {n p : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hsize : ∀ q ∈ S, 128 ≤ q) (hsmall : p < 128) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hd
  have hnot : ¬2 ≤ n.factorization p := by
    intro he
    exact hsmall.not_ge (hsize p ((hS p).mpr ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn).mpr he⟩))
  omega

theorem mod3_factor_repeated {n a z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a = n.factorization 2) (h2 : 2 ∣ n) (h9 : ¬ 9 ∣ n) (h5 : n.factorization 5 = 1)
    (hz : z.Prime) (hz3 : z%3 = 2) (hz5 : z ≠ 5) (hza : z ∣ 2^a+1)
    (ha0 : 0 < a) : z^2 ∣ n := by
  have hdiv := factor_dvd_balance hn Nat.prime_two h2
  rw [←ha,add_comm] at hdiv
  have hz2 : z ≠ 2 := by
    rintro rfl
    have he := dvd_pow_self 2 ha0.ne'
    omega
  have hzn := (hz.dvd_mul.mp (hza.trans hdiv)).resolve_left
    (fun hd => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hd))
  have hpos := hz.factorization_pos_of_dvd hn.2.ne' hzn
  obtain ⟨k,hk⟩ := even_of_five_source hn h9 h5 hz hz5 hz3
  exact (hz.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)

/-- Any divisor with the indicated residue supplies a repeated prime factor. -/
theorem witness_of_divisor {n a d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a = n.factorization 2) (h2 : 2 ∣ n) (h9 : ¬ 9 ∣ n) (h5 : n.factorization 5 = 1)
    (ha0 : 0 < a) (hd : d ∣ 2^a+1) (hd3 : d%3 = 2) (hd5 : ¬5 ∣ d) :
    ∃ z, z.Prime ∧ z ∣ d ∧ z%3 = 2 ∧ z^2 ∣ n := by
  obtain ⟨z,hz,hzd,hz3⟩ := exists_prime_mod3 d hd3
  exact ⟨z,hz,hzd,hz3,mod3_factor_repeated hn ha h2 h9 h5 hz hz3
    (fun he => hd5 (he ▸ hzd)) (hzd.trans hd) ha0⟩

private theorem fourth_residues {a : ℕ} (ha : 4 ∣ a) :
    (2^a+1)%3 = 2 ∧ ¬5 ∣ 2^a+1 := by
  obtain ⟨k,rfl⟩ := ha
  have congruence (m : ℕ) (hm : (2^4 : ℕ) ≡ 1 [MOD m]) :
      (2^(4*k)+1 : ℕ) ≡ 2 [MOD m] := by
    simpa [pow_mul] using (hm.pow k).add_right 1
  have h3 := congruence 3 (by decide)
  have h5 := congruence 5 (by decide)
  change _ % 3 = 2 % 3 at h3
  change _ % 5 = 2 % 5 at h5
  exact ⟨h3, by omega⟩

/-- In the five-chain case the universal residue condition holds for every
superset of the repeated prime factors all of whose primes exceed five. -/
theorem residue_for_every_superset {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hsize : ∀ q ∈ S, 128 ≤ q) (h4 : 4 ∣ padicValNat 2 n)
    (N : Finset ℕ) (hSN : S ⊆ N) (hN : ∀ z ∈ N, z.Prime ∧ 5 < z) :
    (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z%3 = 2) ∧
      ∀ z ∈ N, z%3 = 2 → Even (n.factorization z) := by
  have he3 := factorization_one_below hn.2.ne' Nat.prime_three (by decide) h3 hS hsize (by decide)
  have he5 := factorization_one_below hn.2.ne' (by decide : Nat.Prime 5) (by decide) h5 hS hsize
    (by decide)
  have h9 : ¬9 ∣ n := by
    intro hd
    have he := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp
      (show 3^2 ∣ n from hd)
    omega
  have h3term := factor_dvd_balance hn Nat.prime_three h3
  rw [he3] at h3term
  have h2 : 2 ∣ n := by omega
  have ha := (Nat.factorization_def n Nat.prime_two).symm
  have ha0 : 0 < padicValNat 2 n := ha ▸ Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h2
  obtain ⟨hd3,hd5⟩ := fourth_residues h4
  obtain ⟨z,hz,hzd,hz3,hzs⟩ := witness_of_divisor hn ha h2 h9 he5 ha0 dvd_rfl hd3 hd5
  have hz2 : z ≠ 2 := by
    rintro rfl
    have he := dvd_pow_self 2 ha0.ne'
    omega
  exact ⟨⟨z,hSN ((hS z).mpr ⟨hz,hz2,hzs⟩),hzd,hz3⟩,fun z hzm hz3 =>
    even_of_five_source hn h9 he5 (hN z hzm).1 (by have := (hN z hzm).2; omega) hz3⟩

end E1052Residue

#print axioms E1052Residue.even_of_five_source
#print axioms E1052Residue.witness_of_divisor
#print axioms E1052Residue.residue_for_every_superset
