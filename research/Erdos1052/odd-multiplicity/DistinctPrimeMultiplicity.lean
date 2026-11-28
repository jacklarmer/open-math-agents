import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic


/-! Prime divisors of the cyclotomic layers of `2^(p^j) + 1`. -/

namespace UnitaryCyclo

open Polynomial

/-- Evaluation recovers the integer factor between successive powers of p. -/
theorem layer_mul {p : ℕ} (hp : p.Prime) (ho : Odd p) (j : ℕ) :
    (cyclotomic (p ^ (j + 1)) ℤ).eval (-2) * ((2 : ℤ) ^ (p ^ j) + 1) =
      (2 : ℤ) ^ (p ^ (j + 1)) + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := congrArg (fun f : Polynomial ℤ => f.eval (-2))
    (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p j)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h
  rw [(ho.pow : Odd (p ^ j)).neg_pow, (ho.pow : Odd (p ^ (j + 1))).neg_pow] at h
  linear_combination -h

/-- A prime divisor of the integer cyclotomic value at -2 determines its
prime-power index by its order. The only exceptional base prime is three. -/
theorem order_of_layer {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3)
    (j : ℕ) (hd : (q : ℤ) ∣ (cyclotomic (p ^ (j + 1)) ℤ).eval (-2)) :
    q ≠ p ∧ orderOf (-2 : ZMod q) = p ^ (j + 1) := by
  let : Fact q.Prime := ⟨hq⟩
  have root : (cyclotomic (p ^ (j + 1)) (ZMod q)).IsRoot (-2) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
    rw [Polynomial.IsRoot.def]
    simpa using (cyclotomic.eval_apply (-2 : ℤ) (p ^ (j + 1))
      (Int.castRingHom (ZMod q))).trans h
  have hneq : q ≠ p := by
    rintro rfl
    let : NeZero ((1 : ℕ) : ZMod q) := ⟨by simp⟩
    have hprim : IsPrimitiveRoot (-2 : ZMod q) 1 :=
      (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (m := 1) (k := j + 1)
        (p := q) (R := ZMod q)).1 (by simpa using root)
    have heq : (-2 : ZMod q) = 1 := by simpa using hprim.pow_eq_one
    have hzero : (3 : ZMod q) = 0 := calc
      3 = 1 - (-2 : ZMod q) := by norm_num
      _ = 0 := by rw [heq, sub_self]
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).1
      ((ZMod.natCast_eq_zero_iff 3 q).1 (by simpa using hzero)))
  have hcast : (p : ZMod q) ≠ 0 := fun h =>
    hneq ((Nat.prime_dvd_prime_iff_eq hq hp).1 ((ZMod.natCast_eq_zero_iff _ _).1 h))
  let : NeZero ((p ^ (j + 1) : ℕ) : ZMod q) :=
    ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hcast⟩
  exact ⟨hneq, (isRoot_cyclotomic_iff.1 root).eq_orderOf.symm⟩

/-- An odd multiple of the index produces the expected natural divisor. -/
theorem dvd_pow_add_one_of_order {q k a : ℕ} (ho : Odd a) (hk : k ∣ a)
    (hord : orderOf (-2 : ZMod q) = k) : q ∣ 2 ^ a + 1 := by
  have heq : (-2 : ZMod q) ^ a = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (hord ▸ hk)
  rw [ho.neg_pow] at heq
  apply (ZMod.natCast_eq_zero_iff _ q).1
  push_cast
  linear_combination -heq

end UnitaryCyclo

namespace UnitaryCycloExist

open Polynomial

/-- Adapted from the project's earlier Erdős 1052 reduction by Adam M. Carter. -/
private theorem prime_mod_three (N : ℕ) (hN : N % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 3 = 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hq := Nat.minFac_prime (show N ≠ 1 by omega)
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have h : (N.minFac * k) % 3 = 2 := hk ▸ hN
        rw [Nat.mul_mod, h1] at h
        omega
      have hklt : k < N := by
        have := hq.two_le
        have : 0 < k := by omega
        nlinarith
      obtain ⟨q, hq, hd, hq3⟩ := ih k hklt hk2
      exact ⟨q, hq, hk ▸ hd.trans (dvd_mul_left _ _), hq3⟩

theorem exists_prime_eval_neg_two (p j : ℕ) (hp : p.Prime) (ho : Odd p) (hr : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧
      (q : ℤ) ∣ (cyclotomic (p^(j+1)) ℤ).eval (-2) := by
  let B := (cyclotomic (p^(j+1)) ℤ).eval (-2)
  let : Fact p.Prime := ⟨hp⟩
  have hrel := congrArg (Polynomial.eval (-2 : ℤ))
    (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p j)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hrel
  change B * ((-2 : ℤ)^(p^j) - 1) = (-2 : ℤ)^(p^(j+1)) - 1 at hrel
  rw [(ho.pow).neg_pow, (ho.pow).neg_pow] at hrel
  have hB : 0 ≤ B := by
    by_contra! h
    have hpos : 0 < B * (-(2 : ℤ)^(p^j) - 1) :=
      mul_pos_of_neg_of_neg h (by have := (show (0 : ℤ) < 2^(p^j) by positivity); omega)
    have := (show (0 : ℤ) < 2^(p^(j+1)) by positivity)
    omega
  have hcast : (B : ZMod 3) = (p : ZMod 3) := by
    dsimp only [B]
    rw [cyclotomic_prime_pow_eq_geom_sum hp, eval_finsetSum]
    simp only [eval_pow, eval_X, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]
    rw [show (-2 : ZMod 3) = 1 by decide]
    simp
  have hz : (B.toNat : ℤ) = B := Int.toNat_of_nonneg hB
  have hnat : (B.toNat : ZMod 3) = (p : ZMod 3) := by
    calc
      _ = ((B.toNat : ℤ) : ZMod 3) := by simp only [Int.cast_natCast]
      _ = (p : ZMod 3) := by rw [hz]; exact hcast
  have hbmod := (ZMod.natCast_eq_natCast_iff' B.toNat p 3).mp hnat
  obtain ⟨q,hq,hd,hq3⟩ := prime_mod_three B.toNat (hbmod.trans hr)
  refine ⟨q,hq,hq3,?_⟩
  change (q : ℤ) ∣ B
  rw [← hz]
  exact_mod_cast hd

end UnitaryCycloExist

namespace UnitaryCyclo

/-- Each eligible prime-power divisor of an odd exponent supplies a prime
congruent to two modulo three whose order recovers that divisor. -/
theorem prime_of_prime_power_divisor {a p : ℕ} (ha : Odd a)
    (hp : p.Prime) (hop : Odd p) (hpmod : p % 3 = 2) (j : ℕ)
    (hd : p ^ (j + 1) ∣ a) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ≠ p ∧ q ∣ 2 ^ a + 1 ∧
      orderOf (-2 : ZMod q) = p ^ (j + 1) := by
  obtain ⟨q, hq, hmod, hvalue⟩ :=
    UnitaryCycloExist.exists_prime_eval_neg_two p j hp hop hpmod
  obtain ⟨hne, hord⟩ := order_of_layer hp hq (by omega) j hvalue
  exact ⟨q, hq, hmod, hne, dvd_pow_add_one_of_order ha hd hord, hord⟩

/-- Count distinct prime powers, allowing several powers of the same prime.
Different indices cannot reuse a prime on the right because its order is unique. -/
theorem count_prime_power_divisors {a : ℕ} (ha : Odd a) (indices : Finset ℕ)
    (hi : ∀ d ∈ indices, ∃ p j : ℕ, p.Prime ∧ Odd p ∧ p % 3 = 2 ∧
      d = p ^ (j + 1) ∧ d ∣ a) :
    indices.card ≤ ((2 ^ a + 1).primeFactors.filter (fun q => q % 3 = 2)).card := by
  classical
  let primes := (2 ^ a + 1).primeFactors.filter (fun q => q % 3 = 2)
  have cover : indices ⊆ primes.image (fun q ↦ orderOf (-2 : ZMod q)) := by
    intro d hd
    obtain ⟨p,j,hp,hodd,hr,rfl,hdiv⟩ := hi d hd
    obtain ⟨q,hq,h2,_,hqdiv,hord⟩ := prime_of_prime_power_divisor ha hp hodd hr j hdiv
    apply Finset.mem_image.mpr
    exact ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hq, hqdiv, Nat.succ_ne_zero _⟩, h2⟩, hord⟩
  exact (Finset.card_le_card cover).trans Finset.card_image_le

end UnitaryCyclo

namespace UnitaryMultiplicity

/-- Count prime factors in a congruence class by summing their exponents. -/
theorem countTwo_eq_sum_factorization (a : ℕ) :
    (a.primeFactorsList.filter (fun p => p % 3 == 2)).length =
      ∑ p ∈ a.primeFactors.filter (fun p => p % 3 = 2), a.factorization p := by
  let l := a.primeFactorsList.filter (fun p => p % 3 == 2)
  have hs : l.toFinset = a.primeFactors.filter (fun p => p % 3 = 2) := by
    ext p
    simp [l]
  change l.length = _
  rw [← List.sum_toFinset_count_eq_length l, hs]
  apply Finset.sum_congr rfl
  intro p hp
  have hm := (Finset.mem_filter.mp hp).2
  simp [l, hm, Nat.primeFactorsList_count_eq]

end UnitaryMultiplicity

namespace UnitaryMultiplicity

/-- Encode each occurrence of an eligible prime in the exponent by a different
positive prime power dividing that exponent. -/
theorem primePowerIndices {a : ℕ} (ha : Odd a) :
    ∃ I : Finset ℕ,
      I.card = ∑ p ∈ a.primeFactors.filter (fun p => p % 3 = 2), a.factorization p ∧
      ∀ d ∈ I, ∃ p j : ℕ, p.Prime ∧ Odd p ∧ p % 3 = 2 ∧ d = p^(j+1) ∧ d ∣ a := by
  classical
  let P := a.primeFactors.filter (fun p => p % 3 = 2)
  let J : Finset (Σ _ : ℕ, ℕ) := P.sigma (fun p => Finset.range (a.factorization p))
  let f (s : Σ _ : ℕ, ℕ) := s.1^(s.2+1)
  refine ⟨J.image f, ?_, ?_⟩
  · have hf : Set.InjOn f (J : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨p,i⟩ hp ⟨q,j⟩ hq he
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1
      have hqr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).1).1
      obtain ⟨rfl, rfl⟩ := hpr.pow_inj hqr he
      rfl
    rw [Finset.card_image_of_injOn hf]
    simp [J, P, Finset.card_sigma]
  · intro d hd
    obtain ⟨⟨p,j⟩, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hpP, hj'⟩ := Finset.mem_sigma.mp hj
    obtain ⟨hp', hpmod⟩ := Finset.mem_filter.mp hpP
    have hp := Nat.prime_of_mem_primeFactors hp'
    have hpa := Nat.dvd_of_mem_primeFactors hp'
    obtain ⟨b, hb⟩ := hpa
    have hop : Odd p := (Nat.odd_mul.mp (hb ▸ ha)).1
    refine ⟨p,j,hp,hop,hpmod,rfl,(hp.pow_dvd_iff_le_factorization ha.pos.ne').2 ?_⟩
    exact Finset.mem_range.mp hj'

end UnitaryMultiplicity
namespace UnitaryMultiplicity

/-- An odd exponent forces as many distinct primes congruent to two modulo three
in its power sum as there are prime factors of that residue class, with repetition,
in the exponent. -/
theorem countTwo_le_distinct_two_pow_add_one {a : ℕ} (ha : Odd a) :
    (a.primeFactorsList.filter (fun p => p % 3 == 2)).length ≤
      ((2^a + 1).primeFactors.filter (fun q => q % 3 = 2)).card := by
  obtain ⟨I, hcard, hI⟩ := primePowerIndices ha
  rw [countTwo_eq_sum_factorization, ← hcard]
  exact UnitaryCyclo.count_prime_power_divisors ha I hI

end UnitaryMultiplicity
