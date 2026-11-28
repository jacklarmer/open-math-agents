import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

/-! # Joint odd-divisor counts for every positive exponent -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

namespace GenericJoint

open Polynomial

/-- The quotient of an odd power plus one by its base plus one is odd
whenever the base and the exponent are odd. -/
theorem odd_quotient {q k : ℕ} (hq : Odd q) (hk : Odd k) :
    ∃ g : ℕ, Odd g ∧ q^k+1 = (q+1)*g := by
  obtain ⟨t, rfl⟩ := hk
  obtain ⟨u, hu⟩ := hq
  induction t with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ t ih =>
    obtain ⟨g, hgOdd, hg⟩ := ih
    refine ⟨g+2*(u*q^(2*t+1)), ?_, ?_⟩
    · obtain ⟨r,hr⟩ := hgOdd
      exact ⟨r+u*q^(2*t+1), by omega⟩
    · rw [show 2*(t+1)+1 = 2*t+1+2 by omega, pow_add, pow_two]
      calc
        q^(2*t+1)*(q*q)+1 = (q^(2*t+1)+1)+(q+1)*(2*u*q^(2*t+1)) := by
          rw [hu]
          ring
        _ = _ := by rw [hg]; ring

/-- Beyond the base divisor, every cyclotomic factor is odd for every
odd base. This includes bases congruent to three modulo four. -/
theorem nonbase_odd_blocks {q k : ℕ} (hq : Odd q) (hq7 : 7 ≤ q) (hk : Odd k) :
    ∃ C : ℕ → ℕ, (∀ d ∈ k.divisors.erase 1, Odd (C d) ∧ 1 < C d) ∧
      (∏ d ∈ k.divisors.erase 1, C d) ∣ q^k+1 := by
  let C (d : ℕ) := ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs
  have full : (∏ d ∈ k.divisors, C d) = q^k+1 :=
    FiveDivisor.cyclotomic_plus_one_product hk q (by omega)
  have h1 : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by
    obtain ⟨t,ht⟩ := hk
    omega⟩
  have hbase : C 1 = q+1 := by simp only [C, mul_one, cyclotomic_two,
    eval_add, eval_X, eval_one, ← Nat.cast_add_one, Int.natAbs_natCast]
  have decom := Finset.mul_prod_erase k.divisors C h1
  rw [hbase, full] at decom
  obtain ⟨g,hgodd,hg⟩ := odd_quotient hq hk
  have hg' : ∏ d ∈ k.divisors.erase 1, C d = g :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < q+1) (decom.trans hg)
  refine ⟨C, ?_, ⟨q+1, by simpa only [mul_comm (q+1)] using decom.symm⟩⟩
  intro d hd
  have dvd := Finset.dvd_prod_of_mem C hd
  rw [hg'] at dvd
  refine ⟨hgodd.of_dvd_nat dvd, ?_⟩
  have hdpos := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)
  exact lt_of_le_of_lt (by omega : 1 ≤ q-1)
    (sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := q) (by omega) (by omega))

end GenericJoint

namespace GenericJoint

/-- A higher power of two in the repeated-prime component saves the
corresponding number of places in the simple-prime budget. -/
theorem support_card_surplus {a e z d : ℕ} {P : Finset ℕ}
    (hzo : Odd z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p)
    (hdiv : 2^(d+1) ∣ z^e+1) : P.card+d ≤ a := by
  have hprod : 2^P.card ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨j, hj⟩ := (hP p hp).1.odd_of_ne_two (hP p hp).2
    omega
  have hcore : 2^(d+1) ∣ 1+z^e := by rwa [Nat.add_comm 1]
  have hd : 2^(d+1+P.card) ∣ 2^(a+1)*(z^e*∏ p ∈ P, p) := by
    have h := (mul_dvd_mul hcore hprod).mul_left (2^a+1)
    rw [← mul_assoc, E, mul_assoc] at h
    simpa only [pow_add 2 (d+1)] using h
  by_contra h
  have hl := (pow_dvd_pow 2 (by omega : (a+1)+1 ≤ d+1+P.card)).trans hd
  rw [pow_succ 2 (a+1)] at hl
  have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hl
  rcases Nat.prime_two.dvd_mul.mp hx with hf | hf
  · exact hzo.not_two_dvd_nat (Nat.prime_two.dvd_of_dvd_pow hf)
  · obtain ⟨p,hp,h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hf
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2).symm

theorem support_card_of_four_dvd {a e z : ℕ} {P : Finset ℕ}
    (hzo : Odd z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p)
    (hdiv : 4 ∣ z^e+1) : P.card+1 ≤ a :=
  support_card_surplus (d := 1) hzo hP E hdiv

end GenericJoint

namespace GenericJoint

/-- A two-adic surplus compensates the possible loss of the base
cyclotomic factor, including for odd exponents of the repeated prime. -/
theorem joint_bound_any {a e z m k : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p)
    (ha : a ≠ 0) (he : e ≠ 0)
    (hm : Odd m) (hmd : m ∣ a) (hk : Odd k) (hkd : k ∣ e) :
    m.divisors.card + k.divisors.card ≤ a + (if z ∣ 2^a+1 then 1 else 0) := by
  obtain ⟨S,B,hcard,hB,hBD⟩ := GenericCyclo.two_blocks hz hz7 ha hm hmd
  obtain ⟨v,hev⟩ := hkd
  have hv : v ≠ 0 := by rintro rfl; simp_all
  let q := z^v
  have hq7 : 7 ≤ q := le_trans hz7 (Nat.le_self_pow hv z)
  have hzo : Odd z := hz.odd_of_ne_two (by omega)
  have hqo : Odd q := hzo.pow
  have hpow : q^k = z^e := by
    dsimp [q]
    rw [←pow_mul, hev, Nat.mul_comm v k]
  have budget {T : Finset ℕ} {C : ℕ → ℕ} (hC : ∀ i ∈ T, Odd (C i) ∧ 1 < C i)
      (hCD : (∏ i ∈ T, C i) ∣ q^k+1) : S.card + T.card ≤ P.card := by
    rw [hpow] at hCD
    simpa only [Finset.sdiff_empty] using
      joint_card_of_odd_blocks_subset hz hz7 hP E hB hBD hC hCD (X := ∅) (by simp)
  by_cases hq4 : q % 4 = 1
  · obtain ⟨C,hC,hCD⟩ := FiveDivisor.odd_blocks hk (by omega : 5 ≤ q) hq4
    have hb := budget hC hCD
    have hs := support_card_le hzo hP E
    omega
  · have h4 : 4 ∣ q+1 := by
      obtain ⟨t,ht⟩ := hqo
      omega
    obtain ⟨g,_,hfg⟩ := odd_quotient hqo hk
    have hd4 : 4 ∣ z^e+1 := by rw [←hpow,hfg]; exact h4.mul_right g
    obtain ⟨C,hC,hCD⟩ := nonbase_odd_blocks hqo hq7 hk
    have hb := budget hC hCD
    have h1 : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by
      obtain ⟨t,ht⟩ := hk
      omega⟩
    have hcount := Finset.card_erase_add_one h1
    have hsp := support_card_of_four_dvd hzo hP E hd4
    omega

end GenericJoint

namespace GenericJoint

/-- The joint count for a unitary perfect number for every positive
exponent at the repeated odd prime. -/
theorem all_exponents_unitary {n z m k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hm : Odd m) (hmd : m ∣ n.factorization 2) (hk : Odd k) (hkd : k ∣ n.factorization z) :
    m.divisors.card + k.divisors.card ≤ n.factorization 2 +
        (if z ∣ 2^(n.factorization 2)+1 then 1 else 0) := by
  obtain ⟨ha,he,P,hP,E⟩ := unitary_balance hn hz hz7 hu
  exact joint_bound_any hz hz7 hP E ha he hm hmd hk hkd

end GenericJoint

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3.GenericJoint.all_exponents_unitary
