import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-! # Valuations of simple-prime successors and obstructions at nineteen -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

namespace SuccessorParity

private theorem not_dvd_prime_product {q : ℕ} {P : Finset ℕ}
    (hq : q.Prime) (hp : ∀ p ∈ P, p.Prime) (h : q ∉ P) :
    ¬ q ∣ ∏ p ∈ P, p := by
  intro hd
  obtain ⟨p, hmem, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  exact h ((Nat.prime_dvd_prime_iff_eq hq (hp p hmem)).mp hqp ▸ hmem)

/-- Ordinary primes of the product have exactly one occurrence outside the
two distinguished primes. -/
private theorem simple_prime {a e F G q z : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hP : ∀ p ∈ P, p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (E : F * G = 2^(a+1)*z^e*∏ p ∈ P, p) (hd : q ∣ F) :
    q ∈ P ∧ ¬ q^2 ∣ F := by
  have hblock : ¬ q ∣ 2^(a+1)*z^e := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact hqz ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow h))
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

private theorem no_nine {a e z : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz3 : 3 ≠ z) (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P, p) :
    ¬ 9 ∣ (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) := by
  intro hn
  have hd := (show 3 ∣ 9 by decide).trans hn
  exact (simple_prime hz hP Nat.prime_three (by decide) hz3
    (by simpa only [mul_one] using E : _ * 1 = _) hd).2 hn

private theorem no_pair_bad {a e z : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz3 : 3 ≠ z) (hP : ∀ p ∈ P,p.Prime)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p)
    {r s : ℕ} (hr : r ∈ P) (hs : s ∈ P) (hne : s ≠ r)
    (hmr : r % 3 = 2) (hms : s % 3 = 2) : False := by
  have hr3 : 3 ∣ r+1 := by omega
  have hs3 : 3 ∣ s+1 := by omega
  have hse : s ∈ P.erase r := Finset.mem_erase.mpr ⟨hne, hs⟩
  have hd := hs3.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hse)
  apply no_nine hz hz3 hP E
  apply Dvd.dvd.mul_left
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p+1) hr]
  exact mul_dvd_mul hr3 hd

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

/-- When the sole repeated odd prime is one modulo three, no odd prime two
modulo three can divide any of the simple-prime successors. -/
theorem no_bad_successor {a e z : ℕ} {P : Finset ℕ} (ha : 0 < a) (hz : z.Prime)
    (hzmod : z%3=1) (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p)
    {r p : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrm : r%3=2) (hp : p ∈ P) : ¬ r ∣ p+1 := by
  intro hd
  have hz3 : 3 ≠ z := by rintro rfl; omega
  have hrz : r ≠ z := by omega
  let F := 2^a+1
  let G := 1+z^e
  let S := ∏ v ∈ P, (v+1)
  change F*G*S = _ at E
  have hrS : r ∣ S := hd.trans (Finset.dvd_prod_of_mem _ hp)
  have hfull : r ∣ F*G*S := dvd_mul_of_dvd_right hrS _
  have hbal : (F*G*S)*1 = 2^(a+1)*z^e*∏ x ∈ P,x := by simpa only [mul_one] using E
  obtain ⟨hrP,hrsq⟩ := simple_prime hz hP hr hr2 hrz hbal hfull
  have h3S : 3 ∣ S := (show 3 ∣ r+1 by omega).trans (Finset.dvd_prod_of_mem _ hrP)
  rcases Nat.even_or_odd a with hev | hod
  · obtain ⟨j,hj⟩ := hev
    have h2m : 2^a ≡ 1 [MOD 3] := by
      rw [hj, ← two_mul, pow_mul]
      simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow j
    obtain ⟨q,hq,hqd,hqm⟩ := prime_mod_three F (by
      change (2^a+1)%3 = 2
      change 2^a%3=1 at h2m
      omega)
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2a : 2 ∣ 2^a := dvd_pow_self _ (by omega)
      change 2 ∣ 2^a+1 at hqd
      omega
    have hqz : q ≠ z := by omega
    have hqP := (simple_prime hz hP hq hq2 hqz hbal ((hqd.mul_right G).mul_right S)).1
    have hne : q ≠ r := by
      rintro rfl
      apply hrsq
      rw [pow_two]
      exact mul_dvd_mul (hqd.mul_right G) hrS
    exact no_pair_bad hz hz3 hP E hrP hqP hne hrm hqm
  · have h3F : 3 ∣ F := by simpa [F] using hod.nat_add_dvd_pow_add_pow 2 1
    exact no_nine hz hz3 hP E (mul_dvd_mul (h3F.mul_right G) h3S)

/-- Every member congruent to one modulo three has an odd two-adic
valuation in its successor. -/
theorem successor_two_odd {a e z : ℕ} {P : Finset ℕ} (ha : 0 < a) (hz : z.Prime)
    (hzmod : z%3=1) (hP : ∀ p ∈ P,p.Prime)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p)
    {p : ℕ} (hp : p ∈ P) (hpm : p%3=1) : Odd ((p+1).factorization 2) := by
  obtain ⟨k,u,hu,hh⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p+1 = 2^k*u at hh
  have hu2 := hu.not_two_dvd_nat
  have hk : (p+1).factorization 2 = k := by
    rw [hh, Nat.factorization_mul (by positivity) (by rintro rfl; simp at hu), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hu2, Nat.factorization_pow_self Nat.prime_two, add_zero]
  rw [hk]
  rcases Nat.even_or_odd k with he | ho
  · exfalso
    obtain ⟨j,hj⟩ := he
    have h2m : 2^k ≡ 1 [MOD 3] := by
      rw [hj, ← two_mul, pow_mul]
      simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow j
    change 2^k%3=1 at h2m
    have hm : u%3=2 := by
      have h := congrArg (fun x : ℕ => x%3) hh
      change (p+1)%3 = (2^k*u)%3 at h
      rw [Nat.mul_mod,h2m,one_mul,Nat.mod_mod] at h
      omega
    obtain ⟨q,hq,hqd,hqm⟩ := prime_mod_three u hm
    apply no_bad_successor ha hz hzmod hP E hq (fun h => hu2 (h ▸ hqd)) hqm hp
    rw [hh]
    exact dvd_mul_of_dvd_right hqd _
  · exact ho


/-- If the two-power component supplies a bad simple prime in advance,
no further bad simple prime can divide any simple-prime successor. -/
theorem no_other_bad {a e z : ℕ} {P : Finset ℕ} (hz : z.Prime)
    (hz3 : 3 ≠ z) (hP : ∀ p ∈ P,p.Prime)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p)
    {q r p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hqm : q%3=2)
    (hqd : q ∣ 2^a+1) (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z) (hrm : r%3=2)
    (hp : p ∈ P) : ¬ r ∣ p+1 := by
  intro hd
  let F := 2^a+1
  let G := 1+z^e
  let S := ∏ v ∈ P, (v+1)
  change q ∣ F at hqd
  have hrS : r ∣ S := hd.trans (Finset.dvd_prod_of_mem _ hp)
  have hbal : (F*G*S)*1 = 2^(a+1)*z^e*∏ x ∈ P,x := by simpa only [mul_one] using E
  obtain ⟨hrP,hrsq⟩ := simple_prime hz hP hr hr2 hrz hbal (dvd_mul_of_dvd_right hrS _)
  obtain ⟨hqP,_⟩ := simple_prime hz hP hq hq2 hqz hbal ((hqd.mul_right G).mul_right S)
  have hne : q ≠ r := by
    rintro rfl
    apply hrsq
    rw [pow_two]
    exact mul_dvd_mul (hqd.mul_right G) hrS
  exact no_pair_bad hz hz3 hP E hrP hqP hne hrm hqm

private theorem parity_from_factorization {p z : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hpm : p%3=1)
    (hnobad : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r%3=2 → ¬ r ∣ p+1) :
    Odd ((p+1).factorization 2 + if z%3=2 then (p+1).factorization z else 0) := by
  obtain ⟨k,u,hu,hh⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p+1 = 2^k*u at hh
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨j,w,hwz,hw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 z (by omega)
  have hw0 : w ≠ 0 := by rintro rfl; simp_all
  have hwd : w ∣ p+1 := hh ▸ (hw ▸ dvd_mul_left w (z^j) : w ∣ u).trans (dvd_mul_left u (2^k))
  have hu2 := hu.not_two_dvd_nat
  have hw2 : ¬ 2 ∣ w := fun h => hu2 (hw ▸ dvd_mul_of_dvd_right h _)
  have hwm : w%3=1 := by
    by_contra h
    by_cases h0 : w%3=0
    · have h3 := (Nat.dvd_of_mod_eq_zero h0).trans hwd
      omega
    obtain ⟨r, hr, hd, hmod⟩ := prime_mod_three w (by omega)
    exact hnobad r hr (fun h => hw2 (h ▸ hd)) (fun h => hwz (h ▸ hd)) hmod (hd.trans hwd)
  have hk : (p+1).factorization 2 = k := by
    rw [hh, Nat.factorization_mul (by positivity) hu0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hu2, Nat.factorization_pow_self Nat.prime_two, add_zero]
  have hzt : ¬ z ∣ (2:ℕ)^k := by
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) (hz.dvd_of_dvd_pow h)
    omega
  have hj : (p+1).factorization z = j := by
    rw [hh, Nat.factorization_mul (by positivity) hu0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hzt, zero_add, hw,
      Nat.factorization_mul (pow_ne_zero j hz.ne_zero) hw0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hwz, Nat.factorization_pow_self hz, add_zero]
  have hprod : 2^k*z^j ≡ 2 [MOD 3] := by
    have heq : p+1 = 2^k*z^j*w := by rw [hh,hw,mul_assoc]
    have h := congrArg (fun n : ℕ => n%3) heq
    change (p+1)%3 = (2^k*z^j*w)%3 at h
    rw [Nat.mul_mod _ w,hwm,mul_one,Nat.mod_mod] at h
    change (2^k*z^j)%3=2
    omega
  have hodd (t : ℕ) (ht : 2^t ≡ 2 [MOD 3]) : Odd t := by
    rcases Nat.even_or_odd t with ⟨c,hc⟩ | h
    · exfalso
      have hpow : 2^t ≡ 1 [MOD 3] := by
        rw [hc,← two_mul,pow_mul]
        simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow c
      exact (by decide : ¬ 1 ≡ 2 [MOD 3]) (hpow.symm.trans ht)
    · exact h
  rw [hk,hj]
  split_ifs with h
  · apply hodd
    rw [pow_add]
    exact ((show z ≡ 2 [MOD 3] from h).pow j |>.symm.mul_left _).trans hprod
  · have hz0 : z%3 ≠ 0 := by
      intro h0
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hz).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hz1 : z ≡ 1 [MOD 3] := by change z%3=1; omega
    apply hodd
    simp only [add_zero]
    simpa only [one_pow,mul_one] using ((hz1.pow j).symm.mul_left (2^k)).trans hprod

/-- At a two-exponent twice an odd number, the existing prime 5 forces the
parity identity even when z itself is two modulo three. -/
theorem weighted_successor_two_odd {a e z : ℕ} {P : Finset ℕ}
    (ha : a%4=2) (hz : z.Prime) (hz7 : 7≤z) (hP : ∀ p ∈ P,p.Prime)
    (E : (2^a+1)*(1+z^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*z^e*∏ p ∈ P,p)
    {p : ℕ} (hp : p ∈ P) (hpm : p%3=1) :
    Odd ((p+1).factorization 2 + if z%3=2 then (p+1).factorization z else 0) := by
  have h5 : 5 ∣ 2^a+1 := by
    have heq : a = 2*(2*(a/4)+1) := by omega
    rw [heq,pow_mul]
    simpa using (show Odd (2*(a/4)+1) from ⟨a/4,rfl⟩).nat_add_dvd_pow_add_pow 4 1
  apply parity_from_factorization hz hz7 hpm
  intro r hr hr2 hrz hrm
  exact no_other_bad hz (by omega) hP E (by decide : Nat.Prime 5) (by decide) (by omega)
    (by decide) h5 hr hr2 hrz hrm hp


/-- A core prime whose successor supplies a forbidden simple prime
excludes all odd multiples of the whole seed exponent. -/
theorem exclude_two_hop {a e z d q p : ℕ} {P : Finset ℕ} (ha : 0 < a) (hz : z.Prime)
    (hzm : z%3=1) (hP : ∀ r ∈ P, r.Prime)
    (E : (2^a+1)*(1+z^e)*(∏ r ∈ P,(r+1)) = 2^(a+1)*z^e*∏ r ∈ P,r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hseed : q ∣ z^d+1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hstep : p ∣ q+1)
    (hpm : p%3=1) (hbad : ¬ Odd ((p+1).factorization 2)) (t : ℕ) (ht : Odd t) :
    e ≠ d*t := by
  rintro rfl
  let F := (2^a+1)*(1+z^(d*t))*(∏ r ∈ P,(r+1))
  have B : F*1 = 2^(a+1)*z^(d*t)*∏ r ∈ P,r := by simpa only [mul_one] using E
  have hd : q ∣ 1+z^(d*t) := by
    rw [add_comm 1]
    exact hseed.trans (by simpa only [one_pow, pow_mul] using ht.nat_add_dvd_pow_add_pow (z^d) 1)
  have qP := (simple_prime hz hP hq hq2 hqz B ((dvd_mul_of_dvd_right hd (2^a+1)).mul_right _)).1
  have hpS := hstep.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) qP)
  have pP := (simple_prime hz hP hp hp2 hpz B (dvd_mul_of_dvd_right hpS _)).1
  exact hbad (successor_two_odd ha hz hzm hP E pP hpm)

/-- Reading the binary digits from left to right keeps every intermediate power small. -/
private theorem fold_power (z m r : ℕ) (bits : List ℕ) :
    bits.foldl (fun v b => ((v*v%m)*(z^b%m))%m) (z^r%m) =
    z^(bits.foldl (fun n b => n+n+b) r)%m := by
  induction bits generalizing r with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [← ih (r+r+b)]
    congr 1
    rw [pow_add z (r+r) b, pow_add, Nat.mul_mod (z^r*z^r) (z^b) m,
      Nat.mul_mod (z^r) (z^r) m]

private theorem residue_to_factor (z m n : ℕ) (bits : List ℕ)
    (hs : bits.foldl (fun v b => v+v+b) 0 = n)
    (hc : (bits.foldl (fun v b => ((v*v%m)*(z^b%m))%m) (1%m)+1)%m=0) : m ∣ z^n+1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hx := fold_power z m 0 bits
  rw [hs,pow_zero] at hx
  simpa only [hx, Nat.mod_add_mod] using hc

/-- The dyadic orders are 8 and 9 respectively. Both obstructions pass
through a simple prime that is one modulo three. -/
theorem nineteen_two_hops {a e : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (hP : ∀ r ∈ P, r.Prime)
    (E : (2^a+1)*(1+19^e)*(∏ r ∈ P,(r+1)) = 2^(a+1)*19^e*∏ r ∈ P,r)
    (t : ℕ) (ht : Odd t) : e ≠ 1792*t ∧ e ≠ 93696*t := by
  constructor
  · exact exclude_two_hop (d := 1792) (q := 10753) (p := 283) ha (by decide) (by decide) hP E
      (by norm_num1) (by decide) (by decide)
      (residue_to_factor _ _ _ [1,1,1,0,0,0,0,0,0,0,0] (by decide) (by decide +kernel))
      (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) t ht
  · exact exclude_two_hop (d := 93696) (q := 187393) (p := 43) ha (by decide) (by decide) hP E
      (by norm_num1) (by decide) (by decide)
      (residue_to_factor _ _ _ [1,0,1,1,0,1,1,1,0,0,0,0,0,0,0,0,0] (by decide) (by decide +kernel))
      (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) t ht

end SuccessorParity

namespace SuccessorParity

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
private theorem balance_of_unitary {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (hu : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=z) :
    0 < n.factorization 2 ∧
    (let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({z} : Finset ℕ))
     (∀ p ∈ P, p.Prime) ∧
     (2^(n.factorization 2)+1)*(1+z^(n.factorization z))*(∏ p ∈ P, (p+1)) =
       2^(n.factorization 2+1)*z^(n.factorization z)*∏ p ∈ P, p) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ z → n.factorization p = 1 := by
    intro p hp hp2 hpz
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := by
      intro h
      exact hpz ((hu p).mp ⟨hprime,hp2,(hprime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have hzsq := ((hu z).mpr rfl).2.2
  have hzm : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq, hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzm (by omega) hs
  exact ⟨Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect hn),
    fun p hp => (hP p hp).1, E⟩

/-- The successor valuation law stated directly for ordinary divisors of n. -/
theorem weighted_parity_of_unitary {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z) (hu : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=z)
    (hcase : z%3=1 ∨ n.factorization 2 % 4=2) (hp : p.Prime)
    (hpd : p ∣ n) (hpz : p ≠ z) (hpm : p%3=1) :
    Odd ((p+1).factorization 2 + if z%3=2 then (p+1).factorization z else 0) := by
  obtain ⟨ha,hP,E⟩ := balance_of_unitary hn hz hz7 hu
  have hp2 : p ≠ 2 := by omega
  have hmem : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := by
    simp [hp2,hpz,Nat.mem_primeFactors.mpr ⟨hp,hpd,hn.2.ne'⟩]
  rcases hcase with hm | hm
  · have := successor_two_odd ha hz hm hP E hmem hpm
    simpa [hm] using this
  · exact weighted_successor_two_odd hm hz hz7 hP E hmem hpm

/-- No repeated-19 number can have its 19-exponent in either of these full
odd-multiple progressions. -/
theorem nineteen_exponent_of_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=19) (t : ℕ) (ht : Odd t) :
    n.factorization 19 ≠ 1792*t ∧ n.factorization 19 ≠ 93696*t := by
  obtain ⟨ha,hP,E⟩ := balance_of_unitary hn (by decide : Nat.Prime 19) (by decide) hu
  exact nineteen_two_hops ha hP E t ht

end SuccessorParity

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3.SuccessorParity.weighted_parity_of_unitary
#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3.SuccessorParity.nineteen_exponent_of_unitary
