import ForcedWitness
import Mathlib.NumberTheory.Fermat

/-! # Fermat divisors of the unitary-perfect seed -/

namespace E1052Residue

/-- The Fermat number indexed by `v₂(a)` divides `2^a+1`. If `4 ∣ a`, it is
`2 mod 3` and coprime to 5. -/
theorem fermat_seed_factor {a : ℕ} (ha : a ≠ 0) (h4 : 4 ∣ a) :
    Nat.fermatNumber (a.factorization 2) ∣ 2 ^ a + 1 ∧
    Nat.fermatNumber (a.factorization 2) % 3 = 2 ∧
    ¬ 5 ∣ Nat.fermatNumber (a.factorization 2) := by
  have ht : 2 ≤ a.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp h4
  have hodd : Odd (ordCompl[2] a) := by
    have h := Nat.not_dvd_ordCompl Nat.prime_two ha
    rw [Nat.odd_iff]
    omega
  constructor
  · have h := Odd.nat_add_dvd_pow_add_pow (2 ^ ordProj[2] a) 1 hodd
    simpa only [Nat.fermatNumber, one_pow, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self] using h
  · have hr : 4 ∣ 2 ^ (a.factorization 2) := pow_dvd_pow 2 ht
    obtain ⟨m, hm⟩ := hr
    have hmod := (show 16 ≡ 1 [MOD 15] by decide).pow m
    simp only [one_pow, Nat.ModEq] at hmod
    norm_num at hmod
    simp only [Nat.fermatNumber, hm, pow_mul]
    change (16 ^ m + 1) % 3 = 2 ∧ ¬ 5 ∣ 16 ^ m + 1
    omega

/-- A distinct Fermat index requires a distinct prime in the prescribed kernel. -/
theorem card_fermat_indices_le {T S : Finset ℕ}
    (hw : ∀ t ∈ T, ∃ z ∈ S, z.Prime ∧ z ∣ Nat.fermatNumber t) : T.card ≤ S.card := by
  classical
  have hsub (t : T) : ∃ z : S, (z : ℕ).Prime ∧ (z : ℕ) ∣ Nat.fermatNumber (t : ℕ) := by
    obtain ⟨z, hm, hprime, hdiv⟩ := hw t t.property
    exact ⟨⟨z, hm⟩, hprime, hdiv⟩
  choose f hf using hsub
  apply Finset.card_le_card_of_injective (f := f)
  intro t u he
  apply Subtype.ext
  by_contra hne
  have hd := (hf u).2
  rw [← he] at hd
  have h := Nat.dvd_gcd (hf t).2 hd
  rw [(Nat.coprime_fermatNumber_fermatNumber hne).gcd_eq_one] at h
  exact (hf t).1.not_dvd_one h

private theorem dvd_exponent_class {q r m e : ℕ} (h : r ∣ q ^ m + 1)
    (he : e % (2 * m) = m) : r ∣ q ^ e + 1 := by
  let k := e / (2*m)
  have hv : m * (2*k+1) = e := by
    have hdiv := Nat.mod_add_div e (2*m)
    rw [he] at hdiv
    calc m * (2*k+1) = m + (2*m)*k := by ring
         _ = e := hdiv
  have hodd : Odd (2*k+1) := ⟨k, rfl⟩
  have hmult := Odd.nat_add_dvd_pow_add_pow (q ^ m) 1 hodd
  rw [one_pow, ← pow_mul, hv] at hmult
  exact h.trans hmult

/-- When 5 is already supplied elsewhere and 17, 257 are excluded, the
exponent of the Fermat prime 65537 must be divisible by 16. -/
theorem sixteen_dvd_exponent_65537 {e : ℕ} (he : Even e)
    (h5 : ¬ 5 ∣ 65537 ^ e + 1) (h17 : ¬ 17 ∣ 65537 ^ e + 1)
    (h257 : ¬ 257 ∣ 65537 ^ e + 1) : 16 ∣ e := by
  have h1 := mt (dvd_exponent_class (e := e) (show 5 ∣ 65537 ^ 2 + 1 by decide)) h5
  have h2 := mt (dvd_exponent_class (e := e) (show 17 ∣ 65537 ^ 4 + 1 by decide)) h17
  have h3 := mt (dvd_exponent_class (e := e) (show 257 ∣ 65537 ^ 8 + 1 by decide)) h257
  rcases he with ⟨k, hk⟩
  omega

/-- The repeated prime can be selected from the Fermat factor of the seed. -/
theorem fermat_kernel_witness {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a = n.factorization 2) (h2 : 2 ∣ n) (h9 : ¬ 9 ∣ n) (h5 : n.factorization 5 = 1)
    (ha0 : 0 < a) (h4 : 4 ∣ a) :
    ∃ z, z.Prime ∧ z ∣ Nat.fermatNumber (a.factorization 2) ∧ z % 3 = 2 ∧
      z^2 ∣ n ∧ ∃ k, z = k * 2^(a.factorization 2 + 2) + 1 := by
  obtain ⟨hd, hd3, hd5⟩ := fermat_seed_factor ha0.ne' h4
  obtain ⟨z, hzp, hzd, hz3, hzn⟩ := witness_of_divisor hn ha h2 h9 h5 ha0 hd hd3 hd5
  exact ⟨z, hzp, hzd, hz3, hzn, Nat.fermat_primeFactors_one_lt _ _
    ((Nat.prime_two.pow_dvd_iff_le_factorization ha0.ne').mp h4) hzp hzd⟩

set_option maxRecDepth 4096 in
/-- In the `a = 16 mod 32` family, a simple parent of 5 and the exclusion of
17 and 257 strengthen the repeated Fermat divisor to its sixteenth power. -/
theorem fermat_four_power_dvd {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : n.factorization 2 % 32 = 16) (h9 : ¬ 9 ∣ n)
    (h5 : n.factorization 5 = 1) (h17 : ¬ 17 ∣ n) (h257 : ¬ 257 ∣ n)
    (hr : r.Prime) (hrn : r ∣ n) (hrs : n.factorization r = 1) (hr5 : 5 ∣ r+1) :
    65537^16 ∣ n := by
  have hq : Nat.Prime 65537 := by norm_num
  have hroot := dvd_exponent_class (q := 2) (show 65537 ∣ 2^16+1 by decide) ha
  have hs := factor_dvd_balance hn Nat.prime_two h2
  rw [add_comm] at hs
  have hqn := (hq.dvd_mul.mp (hroot.trans hs)).resolve_left (by decide)
  have hterm := factor_dvd_balance hn hq hqn
  rw [add_comm] at hterm
  have hne : 65537 ≠ r := by rintro rfl; norm_num at hr5
  have hsingle : ¬ 5^2 ∣ n := by
    rw [(show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne', h5]
    decide
  have h5term : ¬ 5 ∣ 65537 ^ n.factorization 65537 + 1 := by
    rw [add_comm]
    exact one_source hn (by decide : Nat.Prime 5) (by decide) hsingle hr hrn hq hqn hne
      (by simpa [hrs, add_comm] using hr5)
  have heven := even_of_five_source hn h9 h5 hq (by decide) (by decide)
  have h16 := sixteen_dvd_exponent_65537 heven h5term
    (fun hh => h17 (((by norm_num : Nat.Prime 17).dvd_mul.mp (hh.trans hterm)).resolve_left (by decide)))
    (fun hh => h257 (((by norm_num : Nat.Prime 257).dvd_mul.mp (hh.trans hterm)).resolve_left (by decide)))
  exact (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (Nat.le_of_dvd (hq.factorization_pos_of_dvd hn.2.ne' hqn) h16)

end E1052Residue
