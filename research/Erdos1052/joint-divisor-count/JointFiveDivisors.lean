import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic

/-! Joint divisor counts for Erdős problem 1052. See README.md for the hypotheses, proof and sources. -/

namespace FiveDivisor

open Polynomial

/-- For odd m, the divisors of 2m outside m are precisely twice the divisors of m. -/
private theorem double_divisors {m : ℕ} (hm : Odd m) :
    (2*m).divisors \ m.divisors = m.divisors.image (2 * ·) := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  ext k
  constructor
  · intro hk
    rcases Finset.mem_sdiff.mp hk with ⟨hk, hn⟩
    have hkd := (Nat.mem_divisors.mp hk).1
    have he : Even k := by
      by_contra h
      have hc : k.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp h)
      exact hn (Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hkd, hm0⟩)
    obtain ⟨r, hr⟩ := he
    have hr' : k = 2*r := by omega
    rw [hr'] at hkd
    exact Finset.mem_image.mpr ⟨r, Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hkd, hm0⟩, hr'.symm⟩
  · intro hk
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1, by omega⟩, ?_⟩
    intro h
    exact hm.not_two_dvd_nat ((dvd_mul_right 2 d).trans (Nat.mem_divisors.mp h).1)

/-- The plus-one factorization indexed by all divisors of an odd exponent. -/
theorem cyclotomic_plus_one_product {m : ℕ} (hm : Odd m) (q : ℕ) (hq : 1 < q) :
    (∏ d ∈ m.divisors, ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs) = q^m+1 := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (d := m) (n := 2*m) (dvd_mul_left _ _) (by omega)
  rw [double_divisors hm, Finset.prod_image (by intro i _ j _ e; change 2*i = 2*j at e; omega)] at h
  apply_fun Polynomial.eval (q : ℤ) at h
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at h
  rw [mul_comm 2 m, pow_mul, pow_two] at h
  have hq' : (1:ℤ) < q := by exact_mod_cast hq
  have hpos : 0 < (q:ℤ)^m-1 := by
    have := one_lt_pow₀ hq' hm0
    omega
  have eq : (∏ d ∈ m.divisors, (cyclotomic (2*d) ℤ).eval (q : ℤ)) = (q:ℤ)^m+1 := by
    apply mul_left_cancel₀ (ne_of_gt hpos)
    linear_combination h
  have habs := congrArg Int.natAbs eq
  rw [← Int.natAbsHom_apply, map_prod] at habs
  simpa only [Int.natAbsHom_apply, ← Nat.cast_one (R := ℤ), ← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast] using habs

/-- Taking the two from the d=1 factor leaves one nontrivial odd block per divisor. -/
theorem odd_blocks {m q : ℕ} (hm : Odd m) (hq : 5 ≤ q) (hq4 : q % 4 = 1) :
    ∃ B : ℕ → ℕ, (∀ d ∈ m.divisors, Odd (B d) ∧ 1 < B d) ∧
      (∏ d ∈ m.divisors, B d) ∣ q^m+1 := by
  let F (d : ℕ) := ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs
  have hF : ∏ d ∈ m.divisors, F d = q^m+1 := cyclotomic_plus_one_product hm q (by omega)
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, (by obtain ⟨k, hk⟩ := hm; omega)⟩
  have hF1 : F 1 = q+1 := by simp only [F, mul_one, cyclotomic_two, eval_add, eval_X, eval_one, ← Nat.cast_add_one, Int.natAbs_natCast]
  let B (d : ℕ) := if d = 1 then (q+1)/2 else F d
  have hstep : 2*(∏ d ∈ m.divisors, B d) = q^m+1 := by
    rw [← hF, ← Finset.mul_prod_erase _ B h1, ← Finset.mul_prod_erase _ F h1, ← mul_assoc]
    congr 1
    · simp only [B, if_true, hF1]
      omega
    · apply Finset.prod_congr rfl
      intro d hd
      simp [B, (Finset.mem_erase.mp hd).1]
  have hpow : q^m % 4 = 1 := by rw [Nat.pow_mod, hq4, one_pow]; decide
  have ho : Odd (∏ d ∈ m.divisors, B d) := Nat.odd_iff.mpr (by omega)
  refine ⟨B, ?_, ⟨2, by simpa [mul_comm] using hstep.symm⟩⟩
  intro d hd
  refine ⟨ho.of_dvd_nat (Finset.dvd_prod_of_mem B hd), ?_⟩
  by_cases heq : d=1
  · simp [B, heq]; omega
  · simp only [B, if_neg heq]
    have hd0 := Nat.pos_of_mem_divisors hd
    have hlt := sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := q) (by omega) (by omega)
    exact lt_of_le_of_lt (by omega : 1 ≤ q - 1) hlt

theorem five_odd_blocks {m v : ℕ} (hm : Odd m) (hv : v ≠ 0) :
    ∃ B : ℕ → ℕ, (∀ d ∈ m.divisors, Odd (B d) ∧ 1 < B d) ∧
      (∏ d ∈ m.divisors, B d) ∣ 5^(v*m)+1 := by
  rw [pow_mul]
  apply odd_blocks hm (Nat.le_self_pow hv 5)
  rw [Nat.pow_mod, show 5%4=1 by decide, one_pow]
  decide

end FiveDivisor

namespace FiveDivisor

open Polynomial

/-- At an even base each cyclotomic factor is already odd. -/
theorem even_base_blocks {m q : ℕ} (hm : Odd m) (hq : 2 ≤ q) (he : Even q) :
    ∃ B : ℕ → ℕ, (∀ d ∈ m.divisors, Odd (B d) ∧ 1 < B d) ∧
      (∏ d ∈ m.divisors, B d) = q^m+1 := by
  let F (d : ℕ) := ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs
  have hprod : ∏ d ∈ m.divisors, F d = q^m+1 :=
    cyclotomic_plus_one_product hm q (by omega)
  have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  have hepow := he.pow_of_ne_zero hm0
  have ho : Odd (∏ d ∈ m.divisors, F d) := by
    rw [hprod]
    obtain ⟨k,hk⟩ := hepow
    exact ⟨k, by omega⟩
  refine ⟨F, ?_, hprod⟩
  intro d hd
  refine ⟨ho.of_dvd_nat (Finset.dvd_prod_of_mem F hd), ?_⟩
  have hd0 := Nat.pos_of_mem_divisors hd
  have hlt := sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := q) (by omega) (by omega)
  exact lt_of_le_of_lt (by omega : 1 ≤ q - 1) hlt

theorem two_odd_blocks {m v : ℕ} (hm : Odd m) (hv : v ≠ 0) :
    ∃ B : ℕ → ℕ, (∀ d ∈ m.divisors, Odd (B d) ∧ 1 < B d) ∧
      (∏ d ∈ m.divisors, B d) = 2^(v*m)+1 := by
  rw [pow_mul]
  exact even_base_blocks hm (Nat.le_self_pow hv 2) ((by decide : Even 2).pow_of_ne_zero hv)

end FiveDivisor

namespace FiveSupport

private theorem not_dvd_prime_product {q : ℕ} {P : Finset ℕ}
    (hq : q.Prime) (hp : ∀ p ∈ P, p.Prime) (h : q ∉ P) :
    ¬ q ∣ ∏ p ∈ P, p := by
  intro hd
  obtain ⟨p, hmem, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  exact h ((Nat.prime_dvd_prime_iff_eq hq (hp p hmem)).mp hqp ▸ hmem)

/-- Ordinary primes of the product have exactly one occurrence outside the
two distinguished primes. -/
theorem simple_prime {a e F G q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (E : F * G = 2^(a+1)*5^e*∏ p ∈ P, p) (hd : q ∣ F) :
    q ∈ P ∧ ¬ q^2 ∣ F := by
  have hblock : ¬ q ∣ 2^(a+1)*5^e := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h))
  have hmem : q ∈ P := by
    by_contra hn
    have hr : q ∣ F * G := hd.mul_right _
    rw [E] at hr
    exact (hq.dvd_mul.mp hr).elim hblock (not_dvd_prime_product hq hP hn)
  refine ⟨hmem, ?_⟩
  intro hsq
  have hr := hsq.mul_right G
  rw [E, pow_two, ← Finset.mul_prod_erase P (fun t => t) hmem, mul_left_comm] at hr
  have hd' := Nat.dvd_of_mul_dvd_mul_left hq.pos hr
  exact (hq.dvd_mul.mp hd').elim hblock (not_dvd_prime_product hq
    (fun p ht => hP p (Finset.mem_of_mem_erase ht)) (Finset.notMem_erase _ _))

end FiveSupport

namespace FiveDivisor

/-- Two different factors cannot have the same least prime divisor when
that prime occurs at most once in a multiple of their product. -/
theorem card_le_simple_support {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (B : ι → ℕ) {P : Finset ℕ} {F : ℕ} (hd : (∏ i ∈ S, B i) ∣ F)
    (hs : ∀ i ∈ S, (B i).minFac ∈ P ∧ ¬ (B i).minFac^2 ∣ F) : S.card ≤ P.card := by
  apply Finset.card_le_card_of_injOn (fun i => (B i).minFac) (fun i hi => (hs i hi).1)
  intro i hi j hj heq
  by_contra hne
  apply (hs i hi).2
  apply dvd_trans _ hd
  rw [← Finset.mul_prod_erase S B hi, pow_two]
  apply mul_dvd_mul (Nat.minFac_dvd _)
  change (B i).minFac = (B j).minFac at heq
  rw [heq]
  exact (Nat.minFac_dvd _).trans
    (Finset.dvd_prod_of_mem B (Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩))

/-- In a five-component unitary balance, the simple primes have enough
two-adic weight to pay for at least one copy of 2 per prime. -/
theorem support_card_le {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p) :
    P.card ≤ a := by
  have heven : 2 ∣ 1+5^e := by
    have ho : Odd (5^e : ℕ) := (by decide : Odd (5 : ℕ)).pow
    obtain ⟨k, hk⟩ := ho
    omega
  have hprod : 2^P.card ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have ho := (hP p hp).1.odd_of_ne_two (hP p hp).2
    obtain ⟨k,hk⟩ := ho
    omega
  have hd : 2^(P.card+1) ∣ 2^(a+1) * (5^e * ∏ p ∈ P, p) := by
    have h := (mul_dvd_mul heven hprod).mul_left (2^a+1)
    rw [← mul_assoc, E, mul_assoc] at h
    simpa only [pow_succ, Nat.mul_comm 2 (2^P.card)] using h
  by_contra h
  have hl := (pow_dvd_pow 2 (by omega : (a+1)+1 ≤ P.card+1)).trans hd
  rw [pow_succ 2 (a+1)] at hl
  have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hl
  rcases Nat.prime_two.dvd_mul.mp hx with hf | hf
  · have := Nat.prime_two.dvd_of_dvd_pow hf
    omega
  · obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hf
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2).symm

end FiveDivisor

namespace FiveObstruction

theorem five_dvd_two_pow_add_one_iff {a : ℕ} : 5 ∣ 2^a+1 ↔ a%4=2 := by
  have hx : 2^(4*(a/4)) ≡ 1 [MOD 5] := by
    rw [pow_mul]
    simpa only [one_pow] using (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (a/4)
  have hy : 2^a ≡ 2^(a%4) [MOD 5] := by
    calc
      2^a = 2^(a%4) * 2^(4*(a/4)) := by rw [← pow_add, Nat.mod_add_div]
      _ ≡ 2^(a%4) [MOD 5] := by simpa only [mul_one] using hx.mul_left (2^(a%4))
  have hz : (2^a+1)%5 = (2^(a%4)+1)%5 := hy.add_right 1
  rw [Nat.dvd_iff_mod_eq_zero, hz]
  have h : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

end FiveObstruction

namespace FiveDivisor

/-- Across both power components, each odd nontrivial block prime to five
costs a distinct simple prime. -/
theorem joint_card_of_odd_blocks {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p)
    {S T : Finset ℕ} {B C : ℕ → ℕ}
    (hB : ∀ i ∈ S, Odd (B i) ∧ 1 < B i ∧ ¬ 5 ∣ B i) (hBD : (∏ i ∈ S, B i) ∣ 2^a+1)
    (hC : ∀ i ∈ T, Odd (C i) ∧ 1 < C i) (hCD : (∏ i ∈ T, C i) ∣ 5^e+1) :
    S.card + T.card ≤ a := by
  let D : ℕ ⊕ ℕ → ℕ := Sum.elim B C
  let U := S.disjSum T
  let F := (2^a+1)*(5^e+1)
  have hprod : (∏ i ∈ U, D i) ∣ F := by
    simpa [U, D, F, Finset.prod_disjSum] using mul_dvd_mul hBD hCD
  have hb (x) (hx : x ∈ U) : Odd (D x) ∧ 1 < D x ∧ ¬ 5 ∣ D x := by
    cases x with
    | inl i => exact hB i (Finset.inl_mem_disjSum.mp hx)
    | inr i =>
      have hi := Finset.inr_mem_disjSum.mp hx
      refine ⟨(hC i hi).1, (hC i hi).2, ?_⟩
      intro h
      have h5 := (h.trans (Finset.dvd_prod_of_mem C hi)).trans hCD
      by_cases hz : e=0
      · simp [hz] at h5
      · have := (Nat.dvd_add_right (dvd_pow_self 5 hz)).mp h5
        omega
  have hcard : U.card ≤ P.card := by
    apply card_le_simple_support U D hprod
    intro i hi
    obtain ⟨ho,hgt,h5⟩ := hb i hi
    have hm := Nat.minFac_dvd (D i)
    have hd := (hm.trans (Finset.dvd_prod_of_mem D hi)).trans hprod
    have h2 : (D i).minFac ≠ 2 := by
      rintro heq
      exact ho.not_two_dvd_nat (heq ▸ hm)
    exact FiveSupport.simple_prime (fun p hp => (hP p hp).1)
      (Nat.minFac_prime (by omega)) h2 (fun heq => h5 (heq ▸ hm))
      (G := ∏ p ∈ P, (p+1)) (by simpa only [F, Nat.add_comm 1] using E) hd
  simpa only [U, Finset.card_disjSum] using hcard.trans (support_card_le hP E)

/-- Joint divisor-count bound, for any odd divisors of both exponents,
throughout every residue class of the two-exponent except two modulo four. -/
theorem joint_count {a e m n : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p)
    (ha : a ≠ 0) (he : e ≠ 0) (hclass : a%4 ≠ 2)
    (hm : Odd m) (hmd : m ∣ a) (hn : Odd n) (hnd : n ∣ e) :
    m.divisors.card + n.divisors.card ≤ a := by
  obtain ⟨v, hav⟩ := hmd
  obtain ⟨w, hew⟩ := hnd
  have hv : v ≠ 0 := by rintro rfl; simp_all
  have hw : w ≠ 0 := by rintro rfl; simp_all
  obtain ⟨B, hB, hBD⟩ := two_odd_blocks hm hv
  obtain ⟨C, hC, hCD⟩ := five_odd_blocks hn hw
  have hprod : (∏ i ∈ m.divisors, B i) ∣ 2^a+1 :=
    dvd_of_eq (by simpa only [hav, Nat.mul_comm v m] using hBD)
  apply joint_card_of_odd_blocks hP E (B := B) _ hprod hC
  · simpa only [hew, Nat.mul_comm w n] using hCD
  · intro i hi
    refine ⟨(hB i hi).1, (hB i hi).2, ?_⟩
    intro h
    exact hclass (FiveObstruction.five_dvd_two_pow_add_one_iff.mp
      ((h.trans (Finset.dvd_prod_of_mem B hi)).trans hprod))

end FiveDivisor

namespace FiveDivisor

/-- The full five-primary content allowed by LTE is already smaller than
the lower estimate for a non-base cyclotomic factor. -/
theorem five_content_lt {d : ℕ} (hd : 1 < d) :
    5^(1 + d.factorization 5) ≤ 3^(Nat.totient (2*d)) := by
  have hpos : 0 < Nat.totient (2*d) := Nat.totient_pos.mpr (by omega)
  have hdvd : 5^(d.factorization 5) ∣ 2*d :=
    (Nat.ordProj_dvd d 5).trans (dvd_mul_left d 2)
  cases hk : d.factorization 5 with
  | zero =>
    have hn : Nat.totient (2*d) ≠ 1 := by
      intro he
      rcases Nat.totient_eq_one_iff.mp he with h | h <;> omega
    calc 5^(1+0) ≤ 3^2 := by decide
         _ ≤ 3^(Nat.totient (2*d)) := Nat.pow_le_pow_right (by decide) (by omega)
  | succ j =>
    rw [hk] at hdvd
    have hphi := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hdvd)
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)] at hphi
    have hline (i : ℕ) : 2*(i+2) ≤ 5^i*4 := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [pow_succ]
        omega
    calc 5^(1+(j+1)) ≤ (3^2)^(1+(j+1)) := Nat.pow_le_pow_left (by decide) _
         _ = 3^(2*(1+(j+1))) := (pow_mul _ _ _).symm
         _ ≤ 3^(Nat.totient (2*d)) := Nat.pow_le_pow_right (by decide) (by
           have := hline j
           omega)

end FiveDivisor

namespace FiveDivisor

open Polynomial

private theorem five_four_lte {d : ℕ} (hd : Odd d) :
    (4^d+1).factorization 5 = 1 + d.factorization 5 := by
  have hp : Nat.Prime 5 := by decide
  let : Fact (Nat.Prime 5) := ⟨hp⟩
  have h := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1)
    (by decide : Odd 5) (by decide) (by decide) hd
  simpa only [Nat.factorization_def _ hp, one_pow,
    show padicValNat 5 (4+1) = 1 from padicValNat.self (by decide)] using h

/-- Every nonbase odd divisor yields a factor with a prime divisor other than five.
The local bound at d uses 4^d+1, even when the factor is used at a larger index. -/
theorem nonfive_four_factor {d : ℕ} (hd : Odd d) (hpos : 1 < d)
    (hphi : 5^(1 + d.factorization 5) ≤ 3^(Nat.totient (2*d))) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p ∣ ((cyclotomic (2*d) ℤ).eval 4).natAbs := by
  let F (i : ℕ) := ((cyclotomic (2*i) ℤ).eval 4).natAbs
  have hlarge : 3^((2*d).totient) < F d := by
    exact sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q := 4) (by omega) (by decide)
  have htot : (∏ i ∈ d.divisors, F i) = 4^d+1 :=
    cyclotomic_plus_one_product hd 4 (by decide)
  have hdiv : F d ∣ 4^d+1 := htot ▸ Finset.dvd_prod_of_mem F (Nat.mem_divisors.mpr
    ⟨dvd_refl _, by omega⟩)
  change ∃ p, p.Prime ∧ p ≠ 5 ∧ p ∣ F d
  by_contra! hn
  have hn0 : F d ≠ 0 := ((Nat.zero_le _).trans_lt hlarge).ne'
  have huniq {p : ℕ} (hp : p.Prime) (hpd : p ∣ F d) : p = 5 := by
    by_contra h
    exact hn p hp h hpd
  have heq := Nat.eq_prime_pow_of_unique_prime_dvd hn0 huniq
  have hlen : (F d).primeFactorsList.length ≤ (4^d+1).factorization 5 := by
    apply (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5)
      (by positivity : 4^d+1 ≠ 0)).mp
    rwa [← heq]
  rw [five_four_lte hd] at hlen
  have hle : F d ≤ 5^(1+d.factorization 5) := by
    calc F d = 5^(F d).primeFactorsList.length := heq
         _ ≤ _ := Nat.pow_le_pow_right (by decide) hlen
  omega

theorem four_blocks_of_phi {m : ℕ} (hm : Odd m)
    (hphi : ∀ d : ℕ, 1 < d → 5^(1+d.factorization 5) ≤ 3^(Nat.totient (2*d))) :
    ∃ B : ℕ → ℕ, (∀ d ∈ m.divisors.erase 1, Odd (B d) ∧ 1 < B d ∧ ¬ 5 ∣ B d) ∧
      (∏ d ∈ m.divisors.erase 1, B d) ∣ 4^m+1 := by
  classical
  let F (i : ℕ) := ((cyclotomic (2*i) ℤ).eval 4).natAbs
  have hprod : (∏ d ∈ m.divisors, F d) = 4^m+1 :=
    cyclotomic_plus_one_product hm 4 (by decide)
  have hbigOdd : Odd (4^m+1) := by
    have he := (show Even 4 by decide).pow_of_ne_zero (show m ≠ 0 by obtain ⟨k,hk⟩ := hm; omega)
    obtain ⟨t,ht⟩ := he
    exact ⟨t, by omega⟩
  have choose (d : ℕ) (hd : d ∈ m.divisors.erase 1) :
      ∃ p : ℕ, Odd p ∧ 1 < p ∧ ¬ 5 ∣ p ∧ p ∣ F d := by
    obtain ⟨hd1, hdm⟩ := Finset.mem_erase.mp hd
    have hgt : 1 < d := by have := Nat.pos_of_mem_divisors hdm; omega
    obtain ⟨p, hp, hp5, hpd⟩ := nonfive_four_factor (hm.of_dvd_nat (Nat.mem_divisors.mp hdm).1) hgt (hphi d hgt)
    have hdiv := hpd.trans (Finset.dvd_prod_of_mem F hdm)
    rw [hprod] at hdiv
    refine ⟨p, hbigOdd.of_dvd_nat hdiv, hp.one_lt, ?_, hpd⟩
    exact fun h => hp5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h).symm
  let B (d : ℕ) := if h : d ∈ m.divisors.erase 1 then (choose d h).choose else 1
  have spec (d : ℕ) (h : d ∈ m.divisors.erase 1) :
      Odd (B d) ∧ 1 < B d ∧ ¬ 5 ∣ B d ∧ B d ∣ F d := by
    simpa only [B, dif_pos h] using (choose d h).choose_spec
  refine ⟨B, fun d h => ⟨(spec d h).1, (spec d h).2.1, (spec d h).2.2.1⟩, ?_⟩
  rw [← hprod]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun d h => (spec d h).2.2.2).trans
    (Finset.prod_dvd_prod_of_subset _ _ F (Finset.erase_subset _ _))

end FiveDivisor

namespace FiveDivisor

/-- The base index corresponds to the exceptional factor five. Every remaining
odd divisor gives a nontrivial odd block coprime to five. -/
theorem four_odd_blocks {m : ℕ} (hm : Odd m) :
    ∃ B : ℕ → ℕ, (∀ d ∈ m.divisors.erase 1, Odd (B d) ∧ 1 < B d ∧ ¬ 5 ∣ B d) ∧
      (∏ d ∈ m.divisors.erase 1, B d) ∣ 4^m+1 :=
  four_blocks_of_phi hm fun _ => five_content_lt

end FiveDivisor

namespace FiveDivisor

/-- The factor 4^m+1 persists for every odd divisor m of an exponent
congruent to two modulo four. -/
theorem four_power_dvd {a m : ℕ} (ha : a%4=2) (hm : Odd m) (hd : m ∣ a) :
    4^m+1 ∣ 2^a+1 := by
  have hh : a = 2*(a/2) := by omega
  have hdm : m ∣ a/2 := hm.coprime_two_right.dvd_of_dvd_mul_left (hh ▸ hd)
  obtain ⟨v,hv⟩ := hdm
  have hvodd : Odd v :=
    (show Odd (a/2) from Nat.odd_iff.mpr (by omega)).of_dvd_nat
      ⟨m, by rw [hv, Nat.mul_comm]⟩
  have heq : a = 2*m*v := calc
    a = 2*(a/2) := hh
    _ = _ := by rw [hv, mul_assoc]
  simpa only [heq, pow_mul, one_pow, show (2:ℕ)^2=4 by decide] using
    hvodd.nat_add_dvd_pow_add_pow (4^m) 1

/-- The base factor five costs at most one divisor in the one exceptional
dyadic layer of the two-exponent. -/
theorem joint_count_all {a e m n : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p)
    (ha : a ≠ 0) (he : e ≠ 0)
    (hm : Odd m) (hmd : m ∣ a) (hn : Odd n) (hnd : n ∣ e) :
    m.divisors.card + n.divisors.card ≤ a + (if a%4=2 then 1 else 0) := by
  by_cases hclass : a%4=2
  · obtain ⟨w,hew⟩ := hnd
    have hw : w ≠ 0 := by rintro rfl; simp_all
    obtain ⟨B,hB,hBD⟩ := four_odd_blocks hm
    obtain ⟨C,hC,hCD⟩ := five_odd_blocks hn hw
    have hbreak := joint_card_of_odd_blocks hP E hB (hBD.trans (four_power_dvd hclass hm hmd))
      hC (by simpa only [hew, Nat.mul_comm w n] using hCD)
    have hm0 : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
    have h1 := Finset.card_erase_add_one
      (show 1 ∈ m.divisors from Nat.mem_divisors.mpr ⟨one_dvd m,hm0⟩)
    rw [if_pos hclass]
    omega
  · simpa only [if_neg hclass, Nat.add_zero] using joint_count hP E ha he hclass hm hmd hn hnd

end FiveDivisor

namespace FiveDivisor

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
/-- The two positive exponents and their balance in the single repeated-five case. -/
theorem five_balance_of_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) :
    n.factorization 2 ≠ 0 ∧ n.factorization 5 ≠ 0 ∧
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2^(n.factorization 2)+1)*(1+5^(n.factorization 5))*(∏ p ∈ P, (p+1)) =
        2^(n.factorization 2+1)*5^(n.factorization 5)*∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro h
      exact hr5 ((hunique r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h5sq := ((hunique 5).mpr rfl).2.2
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans h5sq, hn0⟩
  exact ⟨(Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect hn)).ne',
    ((show Nat.Prime 5 by decide).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h5)).ne',
    _, kernel_balance_one hn h5 (by decide) hs⟩

end FiveDivisor

namespace FiveDivisor

/-- The joint bound on the two distinguished exponents of every unitary
perfect number with a unique repeated odd prime equal to five. -/
theorem joint_all_unitaryPerfect {n m k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (hm : Odd m) (hmd : m ∣ n.factorization 2) (hk : Odd k) (hkd : k ∣ n.factorization 5) :
    m.divisors.card + k.divisors.card ≤
      n.factorization 2 + (if n.factorization 2 % 4 = 2 then 1 else 0) := by
  obtain ⟨ha,he,P,hP,E⟩ := five_balance_of_unitary hn hunique
  exact joint_count_all hP E ha he hm hmd hk hkd

end FiveDivisor

-- Exact type from the root namespace, followed by Lean's axiom report.
example {n m k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hm : Odd m) (hmd : m ∣ n.factorization 2) (hk : Odd k) (hkd : k ∣ n.factorization 5) :
    m.divisors.card + k.divisors.card ≤ n.factorization 2 +
      (if n.factorization 2 % 4 = 2 then 1 else 0) :=
  FiveDivisor.joint_all_unitaryPerfect hn hu hm hmd hk hkd

#print axioms FiveDivisor.joint_all_unitaryPerfect
