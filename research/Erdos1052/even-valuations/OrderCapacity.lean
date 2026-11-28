import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# Distinct repeated primes from prime-power levels

For a unitary perfect number in the repeated-prime branch of Erdős 1052,
write E for the odd exponent of the unique prime q congruent to 2 modulo
3 with odd exponent. For a prime p congruent to 2 modulo 3 dividing E, the
prime-power levels of p supply distinct repeated source primes of orders
p, p², ... for the base -q, provided p does not divide q+1. Primes that
divide q+1 are counted once, separately, because they have order one.

This extends the distinct-prime-index idea from Left to Solve note 200515
by physbuzz. The earlier note 201451 gives a companion multiplicity bound
on the sum of source valuations. The unitary balance and the simple-prime
criterion in this file use the merged Erdős 1052 reductions.
-/

namespace RepeatedOrder

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

/-- A nonexceptional prime-power layer supplies a prime of the full order. -/
theorem layer_prime {q p j : ℕ} (hq : Odd q) (hq3 : q%3=2) (hp : p.Prime)
    (hop : Odd p) (hp3 : p%3=2) (hnp : ¬ p ∣ q+1) :
    ∃ r : ℕ, r.Prime ∧ r%3=2 ∧ r≠2 ∧ r ∣ 1+q^(p^(j+1)) ∧
      orderOf (-(q : ZMod r))=p^(j+1) := by
  let X := q^(p^j)
  have hXo : Odd X := hq.pow
  have hX3 : X % 3 = 2 := by
    obtain ⟨t, ht⟩ := (hop.pow : Odd (p^j))
    have hq' : q ≡ 2 [MOD 3] := hq3
    have modtwo : (2:ℕ)^(p^j) ≡ 2 [MOD 3] := by
      rw [ht, pow_succ, pow_mul]
      simpa only [one_pow, one_mul] using ((show 2^2 ≡ 1 [MOD 3] by decide).pow t).mul_right 2
    exact (hq'.pow (p^j)).trans modtwo
  obtain ⟨B, hB, hBm⟩ := exists_quot_mod (z:=X) hop
  change Nat.ModEq (X+1) B p at hBm
  have hB3 := hBm.of_dvd (by omega : 3 ∣ X+1)
  change B % 3 = p % 3 at hB3
  have hB2 := hBm.of_dvd (by obtain ⟨k, hk⟩ := hXo; omega : 2 ∣ X+1)
  change B % 2 = p % 2 at hB2
  obtain ⟨r, hr, hrB, hr3⟩ := exists_prime_mod3 B (hB3.trans hp3)
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hz := Nat.mod_eq_zero_of_dvd hrB
    have hpodd := Nat.odd_iff.mp hop
    omega
  have hpow : q^(p^(j+1)) = X^p := by rw [pow_succ, pow_mul]
  have hrN : r ∣ 1+q^(p^(j+1)) := by
    rw [hpow, hB]
    exact dvd_mul_of_dvd_right hrB _
  refine ⟨r,hr,hr3,hr2,hrN,?_⟩
  have hpneq : r ≠ p := by
    rintro rfl
    let : Fact r.Prime := ⟨hr⟩
    have hz := (ZMod.natCast_eq_zero_iff (1+q^(r^(j+1))) r).2 hrN
    push_cast at hz
    rw [ZMod.pow_card_pow] at hz
    apply hnp
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast
    linear_combination hz
  let : Fact r.Prime := ⟨hr⟩
  let y : ZMod r := -(q:ZMod r)
  have hy : y^(p^(j+1)) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ r).2 hrN
    push_cast at hz
    rw [show y=-(q:ZMod r) by rfl, (hop.pow : Odd (p^(j+1))).neg_pow]
    linear_combination -hz
  have hproper : ¬ orderOf y ∣ p^j := by
    intro h
    have hlow := orderOf_dvd_iff_pow_eq_one.mp h
    rw [show y=-(q:ZMod r) by rfl, (hop.pow : Odd (p^j)).neg_pow] at hlow
    have hXd : r ∣ X+1 := by
      apply (ZMod.natCast_eq_zero_iff _ r).mp
      dsimp [X]
      push_cast
      linear_combination -hlow
    have hmod := hBm.of_dvd hXd
    have hdiv : r ∣ p := Nat.dvd_of_mod_eq_zero (by rw [← hmod, Nat.mod_eq_zero_of_dvd hrB])
    exact hpneq ((Nat.prime_dvd_prime_iff_eq hr hp).mp hdiv)
  exact Nat.eq_prime_pow_of_dvd_least_prime_pow hp hproper (orderOf_dvd_of_pow_eq_one hy)

end RepeatedOrder

namespace RepeatedSource

/-- Prime powers have distinct orders as both the prime and the positive
exponent vary. Sources of order one can be counted separately. -/
theorem count_prime_power_orders {E q : ℕ} {R : Finset ℕ} (ord : ℕ → ℕ)
    (level : ∀ p ∈ E.primeFactors, p % 3 = 2 → ¬ p ∣ q+1 →
      ∀ j, j < E.factorization p → ∃ r ∈ R, ord r = p^(j+1))
    (exceptional : ∀ p ∈ E.primeFactors, p % 3 = 2 → p ∣ q+1 → p ∈ R ∧ ord p = 1) :
    (∑ p ∈ E.primeFactors.filter (fun p => p % 3 = 2 ∧ ¬ p ∣ q+1), E.factorization p) +
      (E.primeFactors.filter (fun p => p % 3 = 2 ∧ p ∣ q+1)).card ≤ R.card := by
  classical
  let D := E.primeFactors.filter (fun p => p % 3 = 2 ∧ ¬ p ∣ q+1)
  let X := E.primeFactors.filter (fun p => p % 3 = 2 ∧ p ∣ q+1)
  let I : Finset (Σ _ : ℕ, ℕ) := D.sigma fun p => Finset.range (E.factorization p)
  have hx {p : ℕ} (hp : p ∈ X) : p ∈ R ∧ ord p = 1 := by
    obtain ⟨h,hm,hd⟩ := Finset.mem_filter.mp hp
    exact exceptional p h hm hd
  have prime (i : I) : i.val.1.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp i.property).1).1
  have witness (i : I) : ∃ r : ↥(R \ X), ord r = i.val.1^(i.val.2+1) := by
    obtain ⟨hD,hj⟩ := Finset.mem_sigma.mp i.property
    obtain ⟨hp,hm,hnd⟩ := Finset.mem_filter.mp hD
    obtain ⟨r,hr,ho⟩ := level _ hp hm hnd _ (Finset.mem_range.mp hj)
    have hout : r ∉ X := by
      intro hr'
      have hon := (hx hr').2.symm.trans ho
      exact (ne_of_lt (one_lt_pow₀ (prime i).one_lt (Nat.succ_ne_zero _))) hon
    exact ⟨⟨r, Finset.mem_sdiff.mpr ⟨hr,hout⟩⟩, ho⟩
  choose f hf using witness
  have inj : Function.Injective f := by
    intro i j h
    have heq := (hf i).symm.trans ((congrArg (fun r : ↥(R \ X) => ord r) h).trans (hf j))
    obtain ⟨hp,hk⟩ := (prime i).pow_inj (prime j) heq
    exact Subtype.ext (Sigma.ext hp (heq_of_eq hk))
  have hcard : I.card ≤ (R \ X).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  have hsize : I.card = ∑ p ∈ D, E.factorization p := by
    simp [I, Finset.card_sigma]
  change (∑ p ∈ D, E.factorization p) + X.card ≤ R.card
  rw [← hsize, ← Finset.card_sdiff_add_card_eq_card (show X ⊆ R from fun _ h => (hx h).1)]
  exact Nat.add_le_add_right hcard _

end RepeatedSource

namespace RepeatedOrder

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of q_ne_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem odd_cofactor_lift {q E d : ℕ} (he : Odd E) (hd : d ∣ E) :
    1+q^d ∣ 1+q^E := by
  obtain ⟨t, rfl⟩ := hd
  have ht : Odd t := (Nat.odd_mul.mp he).2
  simpa only [one_pow, pow_mul, Nat.add_comm 1] using ht.nat_add_dvd_pow_add_pow (q^d) 1

/-- A prime with the prescribed prime-power order is one of the other repeated odd primes. -/
theorem unitary_level {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (ha : padicValNat 2 n % 2=0)
    (hq : q ∈ n.primeFactors) (hq3 : q%3=2) (he : n.factorization q%2=1)
    (unique : ∀ t ∈ n.primeFactors, t%3=2 → n.factorization t%2=1 → t=q)
    (p : ℕ) (hpE : p ∈ (n.factorization q).primeFactors)
    (hp3 : p%3=2) (hnp : ¬p∣q+1) (j : ℕ) (hj : j < (n.factorization q).factorization p) :
    ∃ r ∈ (S.erase q).filter (fun v => v%3=2), orderOf (-(q : ZMod r)) = p^(j+1) := by
  have hp := Nat.prime_of_mem_primeFactors hpE
  have hodd := Nat.odd_iff.mpr he
  have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpE)
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hqodd : Odd q := hqprime.odd_of_ne_two (q_ne_two ha he)
  obtain ⟨r, hr, hr3, hr2, hrl, hord⟩ := layer_prime (j := j) hqodd hq3 hp hpodd hp3 hnp
  have hex : p^(j+1) ∣ n.factorization q :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr hj
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hr hr2)
    (dvd_two_mul_of_src h hq (hrl.trans (odd_cofactor_lift hodd hex)))
  have hrq : r ≠ q := by
    intro hrq
    subst r
    have hpow : q ∣ q^(p^(j+1)) := dvd_pow_self _ (pow_ne_zero _ hp.ne_zero)
    exact hqprime.not_dvd_one ((Nat.dvd_add_left hpow).1 hrl)
  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨hrq, mem_S_of h hS unique hr hr2 hr3 hrq hrn⟩, hr3⟩, hord⟩

/-- Exceptional exponent primes already divide the base factor and have order one. -/
theorem unitary_exception {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (hq : q ∈ n.primeFactors) (he : n.factorization q%2=1)
    (unique : ∀ t ∈ n.primeFactors, t%3=2 → n.factorization t%2=1 → t=q)
    (p : ℕ) (hpE : p ∈ (n.factorization q).primeFactors)
    (hp3 : p%3=2) (hd : p∣q+1) :
    p ∈ (S.erase q).filter (fun v => v%3=2) ∧ orderOf (-(q : ZMod p))=1 := by
  have hp := Nat.prime_of_mem_primeFactors hpE
  have hodd := Nat.odd_iff.mpr he
  have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpE)
  have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd (2:ℕ)) hpodd
  have hplus : p ∣ 1+q^(n.factorization q) := by
    have h1 := odd_cofactor_lift (q := q) hodd (one_dvd (n.factorization q))
    exact (show p ∣ 1+q^1 by simpa [Nat.add_comm] using hd).trans h1
  have hpn : p ∣ n := dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h hq hplus)
  have hpq : p ≠ q := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).1 hd)
  have heq : ((q+1 : ℕ) : ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).2 hd
  have hneg : -(q : ZMod p)=1 := by push_cast at heq; linear_combination -heq
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpq,
    mem_S_of h hS unique hp hp2 hp3 hpq hpn⟩, hp3⟩, by rw [hneg, orderOf_one]⟩

/-- The regular prime-power levels and the exceptional prime divisors of the
exponent require pairwise distinct repeated primes. -/
theorem unitary_order_count {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (ha : padicValNat 2 n % 2=0)
    (hq : q ∈ n.primeFactors) (hq3 : q%3=2) (he : n.factorization q%2=1)
    (unique : ∀ t ∈ n.primeFactors, t%3=2 → n.factorization t%2=1 → t=q) :
    (∑ p ∈ (n.factorization q).primeFactors.filter (fun p => p%3=2 ∧ ¬p∣q+1),
        (n.factorization q).factorization p) +
        ((n.factorization q).primeFactors.filter (fun p => p%3=2 ∧ p∣q+1)).card
      ≤ ((S.erase q).filter (fun r => r%3=2)).card :=
  RepeatedSource.count_prime_power_orders (fun r => orderOf (-(q : ZMod r)))
    (unitary_level h hS ha hq hq3 he unique) (unitary_exception h hS hq he unique)

end RepeatedOrder

#print axioms RepeatedOrder.unitary_level
#print axioms RepeatedOrder.unitary_exception
#print axioms RepeatedOrder.unitary_order_count
