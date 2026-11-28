import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors

/-! # The divisor count and the branching of simple-prime successors -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

namespace GenericCyclo

/-- A successor has no odd prime divisor distinct from the repeated prime
precisely when both primes suffice to express the entire successor. -/
theorem smooth_endpoint_iff {p z : ℕ} (hz : z.Prime) :
    (¬ ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ p+1) ↔
      ∃ i j : ℕ, p+1 = 2^i*z^j := by
  constructor
  · intro no_root
    obtain ⟨i, m, hm, heq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
    have hm0 : m ≠ 0 := by
      intro h
      simp [h] at heq
    have hp : m = z^m.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd hm0
      intro r hr hdm
      by_contra hne
      apply no_root
      refine ⟨r, hr, ?_, hne, ?_⟩
      · rintro rfl
        exact hm.not_two_dvd_nat hdm
      · exact (show r ∣ p.succ by rw [heq]; exact dvd_mul_of_dvd_right hdm _)
    exact ⟨i, _, heq.trans (congrArg (2^i*·) hp)⟩
  · rintro ⟨i,j,heq⟩ ⟨r,hr,hr2,hrz,hd⟩
    rw [heq] at hd
    rcases hr.dvd_mul.mp hd with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact hrz ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow h))

/-- The finite remaining prime factors provide a decidable test for an
endpoint at which only powers of two and the repeated prime occur. -/
theorem smooth_primeFactors_iff {p z : ℕ} (hz : z.Prime) :
    ((p+1).primeFactors.erase 2).erase z = ∅ ↔ ∃ i j : ℕ, p+1 = 2^i*z^j := by
  rw [← smooth_endpoint_iff hz, Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro h ⟨r, hr, h2, hne, hd⟩
    exact h r ⟨hne, h2, hr, hd, Nat.succ_ne_zero _⟩
  · rintro h r ⟨hne, h2, hr, hd, _⟩
    exact h ⟨r, hr, h2, hne, hd⟩

end GenericCyclo

namespace GenericJoint

/-- Each simple prime outside the two power components occurs in exactly
one successor. Thus counting all prime divisors of the successors gives
an exact count of the remaining simple primes. -/
theorem successor_card_partition {a e z F : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (E : F*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p) :
    (∑ p ∈ P, (((p+1).primeFactors.erase 2).erase z).card) =
      (P.filter (fun p => ¬ p ∣ F)).card := by
  classical
  let C (p : ℕ) := ((p+1).primeFactors.erase 2).erase z
  let G := ∏ p ∈ P, (p+1)
  have mem {p q : ℕ} : q ∈ C p ↔ q ≠ z ∧ q ≠ 2 ∧ q.Prime ∧ q ∣ p+1 := by
    simp [C, Nat.mem_primeFactors]
  have spec {p q : ℕ} (hp : p ∈ P) (hq : q ∈ C p) :
      q ∈ P ∧ ¬ q^2 ∣ F*G := by
    obtain ⟨hne, h2, hq, hd⟩ := mem.mp hq
    have hg : q ∣ G := hd.trans (Finset.dvd_prod_of_mem _ hp)
    exact simple_prime (fun r hr => (hP r hr).1) hq h2 hne hz
      (by simpa only [mul_one] using E : F*G*1 = _) (hg.mul_left F)
  have disj : (P : Set ℕ).PairwiseDisjoint C := by
    intro p hp r hr hpr
    apply Finset.disjoint_left.mpr
    intro q hqp hqr
    apply (spec hp hqp).2
    apply Dvd.dvd.mul_left
    change q^2 ∣ ∏ p ∈ P, (p+1)
    rw [pow_two, ← Finset.mul_prod_erase P (fun p => p+1) hp]
    exact mul_dvd_mul (mem.mp hqp).2.2.2 ((mem.mp hqr).2.2.2.trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hpr.symm, hr⟩)))
  have parts : P.biUnion C = P.filter (fun p => ¬ p ∣ F) := by
    ext q
    rw [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨p,hp,hq⟩
      refine ⟨(spec hp hq).1, ?_⟩
      intro hd
      have hg : q ∣ G := (mem.mp hq).2.2.2.trans (Finset.dvd_prod_of_mem _ hp)
      exact (spec hp hq).2 (by rw [pow_two]; exact mul_dvd_mul hd hg)
    · rintro ⟨hq,hF⟩
      have hq' := (hP q hq).1
      have hqz : q ≠ z := by rintro rfl; exact hzP hq
      have hqR : q ∣ F*G := by
        change q ∣ F*(∏ p ∈ P, (p+1))
        rw [E]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t : ℕ => t) hq) _
      have hg := (hq'.dvd_mul.mp hqR).resolve_left hF
      obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff hq'.prime _).mp hg
      exact ⟨p,hp,mem.mpr ⟨hqz,(hP q hq).2,hq',hd⟩⟩
  change (∑ p ∈ P, (C p).card) = _
  rw [← Finset.card_biUnion disj, parts]

/-- Every independent branching of a successor requires one additional
termination at a prime whose successor has no simple odd divisor. -/
theorem branching_terminal_count {a e z m k : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p)
    (ha : a ≠ 0) (he : e ≠ 0) (heven : Even e)
    (hm : Odd m) (hmd : m ∣ a) (hk : Odd k) (hkd : k ∣ e) :
    m.divisors.card + k.divisors.card +
        (∑ p ∈ P, ((((p+1).primeFactors.erase 2).erase z).card-1)) ≤
      (P.filter (fun p => ((p+1).primeFactors.erase 2).erase z = ∅)).card +
        (if z ∣ 2^a+1 then 1 else 0) := by
  classical
  let C (p : ℕ) := ((p+1).primeFactors.erase 2).erase z
  let F := (2^a+1)*(z^e+1)
  let Y := P.filter (fun p => ¬ p ∣ F)
  let T := P.filter (fun p => C p = ∅)
  have hsplit : (∑ p ∈ P, (C p).card) + T.card =
        P.card + ∑ p ∈ P, ((C p).card-1) := by
    have hword (p : ℕ) : (C p).card + (if C p = ∅ then 1 else 0) =
        1 + ((C p).card-1) := by
      by_cases h : C p = ∅
      · simp [h]
      · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
        simp only [if_neg h, add_zero]
        omega
    simpa [T, Finset.sum_add_distrib] using
      Finset.sum_congr (s₁ := P) rfl (fun p _ => hword p)
  have hledger : (∑ p ∈ P, (C p).card) = Y.card :=
    successor_card_partition hz hP hzP (by simpa only [F, Nat.add_comm 1] using E)
  have hbound := joint_support_subset hz hz7 hP E ha he heven hm hmd hk hkd
    (X := Y) (fun _ hy => (Finset.mem_filter.mp hy).2)
  have hcompl := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P : Y ⊆ P)
  change (P \ Y).card + Y.card = P.card at hcompl
  change m.divisors.card + k.divisors.card + (∑ p ∈ P, ((C p).card-1)) ≤ T.card + _
  omega

end GenericJoint

namespace GenericJoint

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
/-- The number of simple primes whose successors have only 2 and z as prime
factors bounds the two divisor counts. -/
theorem branching_unitary {n z m k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (heven : Even (n.factorization z))
    (hm : Odd m) (hmd : m ∣ n.factorization 2) (hk : Odd k) (hkd : k ∣ n.factorization z) :
    m.divisors.card + k.divisors.card +
      (∑ p ∈ (n.primeFactors.erase 2).erase z, ((((p+1).primeFactors.erase 2).erase z).card-1)) ≤
      (((n.primeFactors.erase 2).erase z).filter
        (fun p => ((p+1).primeFactors.erase 2).erase z = ∅)).card +
      (if z ∣ 2^(n.factorization 2)+1 then 1 else 0) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hrz : r ≠ z) :
      n.factorization r = 1 := by
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro h
      exact hrz ((hu r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have hzsq := ((hu z).mpr rfl).2.2
  have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq, hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzmem (by omega) hs
  have hset : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase z := by
    ext p
    simp [and_comm]
  rw [hset] at E hP
  exact branching_terminal_count hz hz7 hP (by simp) E
    (Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect hn)).ne'
    (hz.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hzmem)).ne'
    heven hm hmd hk hkd

end GenericJoint

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3.GenericCyclo.smooth_primeFactors_iff
#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3.GenericJoint.successor_card_partition
#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3.GenericJoint.branching_unitary
