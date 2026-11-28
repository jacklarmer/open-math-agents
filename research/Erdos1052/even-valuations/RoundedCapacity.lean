import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Rounded capacity at repeated primes

Independent checker reconstruction of Left to Solve note 201451, followed by
a per-prime parity refinement. The opening multiplicity helpers are from
the earlier public CheckedExponentBudget.lean. Sources appear in README.md.
-/

namespace UnitaryMultiplicity

private theorem oddPowModThree {x n : ℕ} (hx : x % 3 = 2) (hn : Odd n) :
    x ^ n % 3 = 2 := by
  obtain ⟨t, rfl⟩ := hn
  induction t with
  | zero => simpa using hx
  | succ t ih =>
      have he : 2 * (t + 1) + 1 = (2*t + 1) + 2 := by omega
      have hs : x^2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hx]
      rw [he, pow_add, Nat.mul_mod, ih, hs]

theorem twoPowOddModThree {b : ℕ} (hb : Odd b) : 2 ^ b % 3 = 2 :=
  oddPowModThree (by decide) hb

/-- Appending an odd multiplier to an exponent gives an integral quotient.
For a base congruent to minus one modulo three, the quotient has the same
residue as the multiplier. -/
theorem oddPowerPlusOneFactor {x k : ℕ} (hx : x % 3 = 2) (hk : Odd k) :
    ∃ q : ℕ, x ^ k + 1 = (x + 1) * q ∧ q % 3 = k % 3 := by
  obtain ⟨t, rfl⟩ := hk
  induction t with
  | zero =>
      exact ⟨1, by simp, by decide⟩
  | succ t ih =>
      obtain ⟨q, hq, hm⟩ := ih
      have hxpos : 1 ≤ x := by omega
      have hxm : (x-1) % 3 = 1 := by omega
      have ho : Odd (2*t+1) := ⟨t, rfl⟩
      have hp := oddPowModThree hx ho
      have he : 2 * (t + 1) + 1 = (2*t + 1) + 2 := by omega
      refine ⟨q+(x-1)*x^(2*t+1), ?_, ?_⟩
      · rw [he, pow_add, mul_add, ← hq]
        have hd := Nat.sub_add_cancel hxpos
        nlinarith only [congrArg (fun z : ℕ => z * ((x+1)*x^(2*t+1))) hd]
      · rw [Nat.add_mod, Nat.mul_mod, hxm, hp, hm, he, Nat.add_mod (2*t+1) 2]

end UnitaryMultiplicity

namespace UnitaryMultiplicity

/-- The number of prime factors congruent to two modulo three, with multiplicity. -/
def omegaTwo (n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p => p % 3 == 2)).length

theorem omegaTwo_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaTwo (a*b) = omegaTwo a + omegaTwo b := by
  have h := (Nat.perm_primeFactorsList_mul ha hb).filter (fun p => p % 3 == 2)
  simpa [omegaTwo] using h.length_eq

private theorem factor_of_prod_mod {l : List ℕ} (h : l.prod % 3 = 2) :
    ∃ q ∈ l, q % 3 = 2 := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    by_cases hp : p % 3 = 2
    · exact ⟨p, by simp, hp⟩
    by_cases hl : l.prod % 3 = 2
    · obtain ⟨q, hq, hqm⟩ := ih hl
      exact ⟨q, List.mem_cons_of_mem _ hq, hqm⟩
    rw [List.prod_cons, Nat.mul_mod] at h
    have hp' : p % 3 = 0 ∨ p % 3 = 1 := by omega
    have hl' : l.prod % 3 = 0 ∨ l.prod % 3 = 1 := by omega
    rcases hp' with hp' | hp' <;> rcases hl' with hl' | hl' <;> simp [hp', hl'] at h

theorem omegaTwo_pos_of_mod {n : ℕ} (hn : n % 3 = 2) : 0 < omegaTwo n := by
  have hprod : n.primeFactorsList.prod % 3 = 2 := by
    rw [Nat.prod_primeFactorsList (by omega : n ≠ 0)]
    exact hn
  obtain ⟨q, hq, hqm⟩ := factor_of_prod_mod hprod
  have hm : q ∈ n.primeFactorsList.filter (fun p => p % 3 == 2) := by
    exact List.mem_filter.mpr ⟨hq, by simpa using hqm⟩
  exact List.length_pos_of_mem hm

end UnitaryMultiplicity

namespace RepeatedCapacity

open UnitaryMultiplicity

private theorem mod_three_pow_odd {x b : ℕ} (hx : x%3=2) (hb : Odd b) :
    x^b%3=2 := by
  have h : x ≡ 2 [MOD 3] := hx
  exact (show x^b%3=2^b%3 from h.pow b).trans (twoPowOddModThree hb)

/-- Odd exponents contribute one factor congruent to two modulo three
for each occurrence of such a prime in their prime factorization.
The initial factor x+1 is preserved on the left of the inequality. -/
theorem weighted_power_count {x e : ℕ} (hx : x%3=2) (he : Odd e) :
    omegaTwo e + omegaTwo (x+1) ≤ omegaTwo (x^e+1) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases h1 : e=1
    · subst e
      simp [omegaTwo]
    obtain ⟨p, hp, b, hab⟩ := Nat.exists_prime_and_dvd h1
    subst e
    obtain ⟨hop, hob⟩ := Nat.odd_mul.mp he
    have hb : 0 < b := by obtain ⟨k,hk⟩ := hob; omega
    have hlt : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb
    have hrec := ih b hlt hob
    obtain ⟨T,hT,hm⟩ := oddPowerPlusOneFactor (mod_three_pow_odd hx hob) hop
    have ht0 : T ≠ 0 := by intro h; simp [h] at hT
    rw [← pow_mul, mul_comm b p] at hT
    rw [hT, omegaTwo_mul hp.ne_zero hb.ne', omegaTwo_mul (by positivity) ht0]
    by_cases hpm : p%3=2
    · have hpos := omegaTwo_pos_of_mod (hm.trans hpm)
      have hw : omegaTwo p=1 := by simp [omegaTwo, Nat.primeFactorsList_prime hp, hpm]
      omega
    · have hw : omegaTwo p=0 := by simp [omegaTwo, Nat.primeFactorsList_prime hp, hpm]
      omega

private theorem odd_quotient {x e : ℕ} (hx : Odd x) (he : Odd e) :
    ∃ Q : ℕ, Odd Q ∧ x^e+1 = (x+1)*Q := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨j,rfl⟩ := he
  induction j with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ j ih =>
    obtain ⟨Q,hQ,h⟩ := ih
    refine ⟨Q+(2*s)*x^(2*j+1), ?_, ?_⟩
    · obtain ⟨b,hb⟩ := hQ
      exact ⟨b+s*x^(2*j+1), by rw [hb]; ring⟩
    · rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add,mul_add,←h]
      rw [hs]
      ring

/-- Independent reconstruction of the quotient assertion in Left to Solve
note 201451. In particular the witnesses for different exponent prime
occurrences may be the same prime, with each occurrence counted. -/
theorem quotient_count {x e : ℕ} (hx : x%3=2) (hxo : Odd x) (he : Odd e) :
    ∃ Q : ℕ, Odd Q ∧ x^e+1=(x+1)*Q ∧ omegaTwo e ≤ omegaTwo Q := by
  obtain ⟨Q,hQ,h⟩ := odd_quotient hxo he
  refine ⟨Q,hQ,h,?_⟩
  have hu := weighted_power_count hx he
  have h0 : Q ≠ 0 := by obtain ⟨t,ht⟩ := hQ; omega
  rw [h, omegaTwo_mul (by positivity) h0] at hu
  omega

end RepeatedCapacity

namespace CheckedCapacity

/-- Count the prime factors congruent to two modulo three with their full
multiplicities in any finite set containing their support. -/
theorem supported_count {M : ℕ} (R : Finset ℕ)
    (hs : ∀ p : ℕ, p.Prime → p ∣ M → p % 3 = 2 → p ∈ R) :
    UnitaryMultiplicity.omegaTwo M ≤ ∑ p ∈ R, M.factorization p := by
  let L := M.primeFactorsList.filter (fun p => p % 3 == 2)
  have hsub : L.toFinset ⊆ R := by
    intro p hp
    obtain ⟨hm, htwo⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact hs p (Nat.prime_of_mem_primeFactorsList hm) (Nat.dvd_of_mem_primeFactorsList hm)
      (by simpa using htwo)
  calc
    UnitaryMultiplicity.omegaTwo M = ∑ p ∈ L.toFinset, L.count p :=
      (List.sum_toFinset_count_eq_length L).symm
    _ ≤ ∑ p ∈ L.toFinset, M.factorization p := by
      apply Finset.sum_le_sum
      intro p _
      rw [← Nat.primeFactorsList_count_eq]
      exact List.Sublist.count_le p List.filter_sublist
    _ ≤ ∑ p ∈ R, M.factorization p := Finset.sum_le_sum_of_subset hsub

/-- An odd multiplicity in a divisor consumes at least one additional
unit at any prime with an even multiplicity in the host integer. -/
theorem rounded_capacity {M n : ℕ} (R : Finset ℕ) (hn : n ≠ 0) (hdiv : M ∣ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ M → p % 3 = 2 → p ∈ R)
    (heven : ∀ p ∈ R, n.factorization p % 2 = 0) :
    UnitaryMultiplicity.omegaTwo M + (R.filter (fun p => M.factorization p % 2 = 1)).card ≤
      ∑ p ∈ R, n.factorization p := by
  have hM : M ≠ 0 := by rintro rfl; simp_all
  have hle := (Nat.factorization_le_iff_dvd hM hn).mpr hdiv
  calc
    _ ≤ (∑ p ∈ R, M.factorization p) + (R.filter (fun p => M.factorization p % 2 = 1)).card :=
      Nat.add_le_add_right (supported_count R hs) _
    _ = ∑ p ∈ R, (M.factorization p + if M.factorization p % 2 = 1 then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_add_distrib]
    _ ≤ ∑ p ∈ R, n.factorization p := by
      apply Finset.sum_le_sum
      intro p hp
      have hv : M.factorization p ≤ n.factorization p := hle p
      have he := heven p hp
      split <;> omega

end CheckedCapacity

namespace UnitarySource

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

/-- Distinct prime-power components can be multiplied before taking the
odd part of the unitary-divisor identity. -/
theorem product_dvd {n q Q t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2)
    (heq : (q+1)*Q = q^(n.factorization q)+1) (hQ : Odd Q) (ht : Odd t)
    (htd : t ∣ 2^(padicValNat 2 n)+1) : Q*t ∣ n := by
  let F (p : ℕ) := 1 + p^(n.factorization p)
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hQd : Q ∣ F q := by
    change Q ∣ 1 + q^(n.factorization q)
    rw [Nat.add_comm 1, ← heq]
    exact dvd_mul_left _ _
  have ht2 : t ∣ F 2 := by
    simpa only [F, Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using htd
  have hd : Q*t ∣ ∏ p ∈ n.primeFactors, F p := by
    rw [← Finset.mul_prod_erase n.primeFactors F hq]
    exact mul_dvd_mul hQd (ht2.trans
      (Finset.dvd_prod_of_mem F (Finset.mem_erase.mpr ⟨hq2.symm,htwo⟩)))
  have hbal : (∏ p ∈ n.primeFactors, F p) = 2*n := prod_eq_two_mul hn
  rw [hbal] at hd
  exact (Nat.coprime_two_right.mpr (hQ.mul ht)).dvd_of_dvd_mul_left hd

/-- A bad-residue prime in the product, other than the distinguished odd
source q, belongs to the repeated set with the same residue. The uniqueness
hypothesis is the one used by the ancestor's mem_S_of lemma. -/
theorem filtered_members {n q Q t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hu : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hodd : Odd (Q*t)) (hd : Q*t ∣ n) :
    ((Q*t).primeFactors.filter (fun r => r%3=2 ∧ r ≠ q)) ⊆ S.filter (fun r => r%3=2) := by
  intro r hr
  obtain ⟨hpr, hr3, hrq⟩ := Finset.mem_filter.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hpr
  have hrd := Nat.dvd_of_mem_primeFactors hpr
  have hr2 : r ≠ 2 := fun eq => hodd.not_two_dvd_nat (eq ▸ hrd)
  have hrn := hrd.trans hd
  have hmem := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn.2.ne'⟩
  have hpos := hrp.factorization_pos_of_dvd hn.2.ne' hrn
  have hne : n.factorization r%2 ≠ 1 := fun h => hrq (hu r hmem hr3 h)
  exact Finset.mem_filter.mpr ⟨(hS r).mpr ⟨hrp,hr2,
    (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩, hr3⟩

end UnitarySource

namespace RepeatedCapacity

open UnitaryMultiplicity

/-- An odd valuation of the combined divisor at a nondistinguished
two-modulo-three prime incurs a separate unit of capacity. -/
theorem unitary_rounded_capacity {n q t : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (hq : q∈n.primeFactors) (hq2 : q≠2) (hq3 : q%3=2)
    (he : Odd (n.factorization q))
    (hu : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (ht : t ∣ 2^(padicValNat 2 n)+1) (htq : ¬ q ∣ t) :
    let Q := (q^(n.factorization q)+1)/(q+1)
    let R := S.filter (fun p => p≠q ∧ p%3=2)
    omegaTwo (n.factorization q) + omegaTwo t +
      (R.filter (fun p => (Q*t).factorization p % 2 = 1)).card ≤
      ∑ p ∈ R, n.factorization p := by
  classical
  obtain ⟨Q,hQo,heq,hW⟩ := quotient_count hq3 ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2) he
  have hQval : (q^(n.factorization q)+1)/(q+1)=Q := by rw [heq]; simp
  dsimp only
  rw [hQval]
  have hn0 := hn.2.ne'
  have h2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have ha : 0 < padicValNat 2 n := by
    simpa only [← Nat.factorization_def n Nat.prime_two] using
      Nat.prime_two.factorization_pos_of_dvd hn0 h2
  have ho : Odd (2^(padicValNat 2 n)+1) := by
    have hv : Even ((2:ℕ)^(padicValNat 2 n)) := (by decide : Even (2:ℕ)).pow_of_ne_zero ha.ne'
    exact Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hv)
  have hto := ho.of_dvd_nat ht
  have hd := UnitarySource.product_dvd hn hq hq2 heq.symm hQo hto ht
  have hsub := UnitarySource.filtered_members hn hS hu (hQo.mul hto) hd
  have hqQ : ¬ q ∣ Q := by
    intro h
    have hh := h.trans (dvd_mul_left Q (q+1))
    rw [← heq] at hh
    have he0 : n.factorization q ≠ 0 := by obtain ⟨w,hw⟩ := he; omega
    have h1 := (Nat.dvd_add_right (dvd_pow_self q he0)).mp hh
    exact (Nat.prime_of_mem_primeFactors hq).not_dvd_one h1
  let R := S.filter (fun p => p≠q ∧ p%3=2)
  have hm (p : ℕ) (hp : p.Prime) (hpd : p∣Q*t) (hp3 : p%3=2) : p ∈ R := by
    have hpq : p≠q := by rintro rfl; exact (hp.dvd_mul.mp hpd).elim hqQ htq
    have hne : Q*t ≠ 0 := by have := hQo.mul hto; obtain ⟨j,hj⟩ := this; omega
    have hmem := hsub (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,hne⟩,hp3,hpq⟩)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1,hpq,hp3⟩
  have evenR (p : ℕ) (hp : p∈R) : n.factorization p%2=0 := by
    obtain ⟨hin,hpq,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime,_,hsq⟩ := (hS p).mp hin
    have hpf := Nat.mem_primeFactors.mpr ⟨hprime,(dvd_pow_self p (by decide : 2≠0)).trans hsq,hn0⟩
    have hne : n.factorization p%2≠1 := fun h => hpq (hu p hpf hp3 h)
    omega
  have hc := CheckedCapacity.rounded_capacity R hn0 hd hm evenR
  have hQ0 : Q ≠ 0 := by obtain ⟨i,hi⟩ := hQo; omega
  have ht0 : t ≠ 0 := by obtain ⟨i,hi⟩ := hto; omega
  rw [omegaTwo_mul hQ0 ht0] at hc
  exact (Nat.add_le_add_right (Nat.add_le_add_right hW _) _).trans hc

end RepeatedCapacity

namespace CheckedCapacity
/-- These source parameters illustrate two separate odd local costs. -/
theorem source_example :
    (17:ℕ)^3 ∣ 2^(4*17^2)+1 ∧ (5^5+1)/(5+1) = (521:ℕ) ∧
    Nat.Prime 521 ∧
    UnitaryMultiplicity.omegaTwo 5 + UnitaryMultiplicity.omegaTwo (17^3) = 4 ∧
    (521*17^3 : ℕ).factorization 17 = 3 ∧ (521*17^3 : ℕ).factorization 521 = 1 := by
  decide +kernel
end CheckedCapacity

#print axioms RepeatedCapacity.unitary_rounded_capacity
