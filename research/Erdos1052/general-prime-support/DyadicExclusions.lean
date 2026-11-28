import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Three forbidden exponent progressions for all repeated primes below 2100 -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

namespace FiveSupport

private theorem factor_of_prod_mod {l : List ℕ} (h : l.prod % 3 = 2) :
    ∃ q ∈ l, q % 3 = 2 := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    by_cases hp : p % 3 = 2
    · exact ⟨p, by simp, hp⟩
    by_cases hl : l.prod % 3 = 2
    · obtain ⟨q,hq,hqm⟩ := ih hl
      exact ⟨q, List.mem_cons_of_mem _ hq, hqm⟩
    rw [List.prod_cons, Nat.mul_mod] at h
    have hp' : p % 3 = 0 ∨ p % 3 = 1 := by omega
    have hl' : l.prod % 3 = 0 ∨ l.prod % 3 = 1 := by omega
    rcases hp' with h₁ | h₁ <;> rcases hl' with h₂ | h₂ <;> simp [h₁,h₂] at h

/-- In an integer congruent to two modulo twelve, a prime factor congruent
to five modulo six that occurs once forces another such prime factor. -/
theorem second_bad_prime_mod_twelve {M r : ℕ} (hM : M % 12 = 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hm : r % 3 = 2) (hd : r ∣ M) (hsq : ¬r^2 ∣ M) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ r ∧ s % 3 = 2 ∧ s ∣ M := by
  have h4 : M % 4 = 2 := by omega
  have h3 : M % 3 = 2 := by omega
  obtain ⟨u,hu⟩ : 2 ∣ M := by omega
  have hdr : r ∣ u := by
    rw [hu] at hd
    exact (hr.dvd_mul.mp hd).resolve_left (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  obtain ⟨t,ht⟩ := hdr
  have hx : M = (2*r)*t := by rw [hu, ht, mul_assoc]
  have htm : t % 3 = 2 := by
    have hx3 := congrArg (fun n : ℕ => n%3) hx
    change M%3 = ((2*r)*t)%3 at hx3
    rw [Nat.mul_mod (2*r), Nat.mul_mod 2, hm, h3] at hx3
    simpa [Nat.mod_mod] using hx3.symm
  have hprod : t.primeFactorsList.prod % 3 = 2 := by
    rw [Nat.prod_primeFactorsList (by omega : t ≠ 0)]
    exact htm
  obtain ⟨s, hs, hsm⟩ := factor_of_prod_mod hprod
  obtain ⟨z, hz⟩ := Nat.dvd_of_mem_primeFactorsList hs
  refine ⟨s, Nat.prime_of_mem_primeFactorsList hs, ?_, ?_, hsm, ?_⟩
  · rintro rfl
    have : 4 ∣ M := ⟨r*z, by rw [hx, hz]; ring⟩
    omega
  · rintro rfl
    apply hsq
    exact ⟨2*z, by rw [hx, hz]; ring⟩
  · exact ⟨2*r*z, by rw [hx, hz]; ring⟩

end FiveSupport

namespace CoreModThree

/-- For an even exponent, an odd prime in the repeated-prime component
cannot be two modulo three. This support restriction also appears in
the project's earlier work on residues of the core component. -/
theorem no_bad {a e z p : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (hz7 : 7 ≤ z) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*(1+z^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*z^e*∏ q ∈ P, q)
    (he : Even e) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1+z^e) : p%3 ≠ 2 := by
  intro hm
  have hall := fun q hq => (hP q hq).1
  have simple {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hdr : r ∣ 1+z^e) :
      r ∈ P ∧ ¬ r^2 ∣ 1+z^e := by
    have hrz : r ≠ z := by
      rintro rfl
      by_cases h0 : e=0
      · simp [h0] at hdr
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hdr)
      · have h1 := (Nat.dvd_add_iff_left (dvd_pow_self r h0)).mpr hdr
        exact hr.not_dvd_one h1
    exact GenericJoint.simple_prime (a:=a) (e:=e) hall hr hr2 hrz hz (G := (2^a+1)*(∏ q ∈ P, (q+1)))
      (by simpa only [mul_assoc, mul_left_comm, mul_comm] using E) hdr
  have h12 : (1+z^e)%12=2 := by
    have hn3 : ¬ 3 ∣ z := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hz).mp h
      omega
    have hn2 : ¬ 2 ∣ z := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp h
      omega
    have hmz : z%12=1 ∨ z%12=5 ∨ z%12=7 ∨ z%12=11 := by omega
    have hsq : z^2 % 12 = 1 := by
      rw [Nat.pow_mod]
      rcases hmz with h|h|h|h <;> rw [h]
    obtain ⟨j, hj⟩ := he
    rw [hj, ← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod, hsq, one_pow]
    decide
  obtain ⟨hpP, hsq⟩ := simple hp hp2 hd
  obtain ⟨r,hr,hr2,hne,hrm,hdr⟩ :=
    FiveSupport.second_bad_prime_mod_twelve h12 hp hp2 hm hd hsq
  have hrP := (simple hr hr2 hdr).1
  have hdp : 3 ∣ p+1 := by omega
  have hdr' : 3 ∣ r+1 := by omega
  have h9 : 9 ∣ ∏ q ∈ P, (q+1) := by
    rw [← Finset.mul_prod_erase P (fun q : ℕ => q+1) hpP]
    exact mul_dvd_mul hdp (hdr'.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1)
      (Finset.mem_erase.mpr ⟨hne, hrP⟩)))
  have full := h9.mul_left ((2^a+1)*(1+z^e))
  exact (GenericJoint.simple_prime hall Nat.prime_three (by decide) (by omega) hz (G := 1)
    (by simpa only [mul_one] using E) ((show 3 ∣ 9 by decide).trans full)).2 full

end CoreModThree

namespace DyadicCover

/-- Reading the binary digits from left to right keeps every intermediate power small. -/
private theorem fold_power (z m r : ℕ) (bits : List ℕ) :
    bits.foldl (fun v b => ((v^2%m)*(z^b%m))%m) (z^r%m) =
    z^(bits.foldl (fun n b => n+n+b) r)%m := by
  induction bits generalizing r with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [← ih (r+r+b)]
    congr 1
    rw [pow_two]
    rw [pow_add z (r+r) b, pow_add, Nat.mul_mod (z^r*z^r) (z^b) m,
      Nat.mul_mod (z^r) (z^r) m]

private theorem factor_from_table {z : ℕ} {bits mods : List ℕ} {d : ℕ}
    (shape : bits.foldl (fun n b => n+n+b) 0 = d)
    (hit : mods.any (fun m =>
      m%2=1 && m%3=2 &&
        (bits.foldl (fun v b => ((v^2%m)*(z^b%m))%m) (1%m) + 1)%m = 0) = true) :
    ∃ m : ℕ, m%2=1 ∧ m%3=2 ∧ m ∣ z^d+1 := by
  obtain ⟨m, _, h⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨m,h.1.1,h.1.2,Nat.dvd_of_mod_eq_zero ?_⟩
  have hp := fold_power z m 0 bits
  rw [pow_zero,shape] at hp
  simpa only [hp,Nat.mod_add_mod] using h.2

private theorem prime_passes_trial {z : ℕ} (hp : z.Prime) :
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).all
      (fun p => p ≤ 1 || p = z || z%p ≠ 0) = true := by
  apply List.all_eq_true.mpr
  intro p _
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_contra! h
  have hdiv := Nat.dvd_of_mod_eq_zero h.2
  rcases (Nat.dvd_prime hp).mp hdiv with h1 | h1 <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem cover6 {z : ℕ} (hprime : z.Prime) (hmin : 7 ≤ z) (hmax : z < 2100) :
    ∃ m : ℕ, m%2=1 ∧ m%3=2 ∧ m ∣ z^17600+1 := by
  let bits : List ℕ := [1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]
  let mods : List ℕ := [35201, 1409, 641, 14081, 257, 54401, 16001, 9857, 1765121, 985601, 841601, 622337, 204161, 98561, 92801, 25601, 19073]
  have table : (List.range 2100).all (fun w => if ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).all
        (fun p => p ≤ 1 || p = w || w%p ≠ 0) && 7 ≤ w then
      mods.any (fun m => m%2=1 && m%3=2 &&
        (bits.foldl (fun v b => ((v^2%m)*(w^b%m))%m) (1%m) + 1)%m = 0) else true) = true := by
    decide +kernel
  exact factor_from_table (bits:=bits) (mods:=mods) (by decide)
    (by
      have hrow := List.all_eq_true.mp table z (List.mem_range.mpr hmax)
      rw [prime_passes_trial hprime] at hrow
      simpa only [hmin, decide_true, Bool.true_and, if_true] using hrow)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem cover7 {z : ℕ} (hprime : z.Prime) (hmin : 7 ≤ z) (hmax : z < 2100) :
    ∃ m : ℕ, m%2=1 ∧ m%3=2 ∧ m ∣ z^1724800+1 := by
  let bits : List ℕ := [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0]
  let mods : List ℕ := [257, 14081, 689921, 98561, 985601, 125441, 275969, 17921, 6307841, 1103873, 113921, 70913, 50177, 25601]
  have table : (List.range 2100).all (fun w => if ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).all
        (fun p => p ≤ 1 || p = w || w%p ≠ 0) && 7 ≤ w then
      mods.any (fun m => m%2=1 && m%3=2 &&
        (bits.foldl (fun v b => ((v^2%m)*(w^b%m))%m) (1%m) + 1)%m = 0) else true) = true := by
    decide +kernel
  exact factor_from_table (bits:=bits) (mods:=mods) (by decide)
    (by
      have hrow := List.all_eq_true.mp table z (List.mem_range.mpr hmax)
      rw [prime_passes_trial hprime] at hrow
      simpa only [hmin, decide_true, Bool.true_and, if_true] using hrow)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem cover8 {z : ℕ} (hprime : z.Prime) (hmin : 7 ≤ z) (hmax : z < 2100) :
    ∃ m : ℕ, m%2=1 ∧ m%3=2 ∧ m ∣ z^3449600+1 := by
  let bits : List ℕ := [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  let mods : List ℕ := [275969, 125441, 17921, 25601, 50177, 1103873, 985601, 40961, 340481]
  have table : (List.range 2100).all (fun w => if ([2,3,5,7,11,13,17,19,23,29,31,37,41,43] : List ℕ).all
        (fun p => p ≤ 1 || p = w || w%p ≠ 0) && 7 ≤ w then
      mods.any (fun m => m%2=1 && m%3=2 &&
        (bits.foldl (fun v b => ((v^2%m)*(w^b%m))%m) (1%m) + 1)%m = 0) else true) = true := by
    decide +kernel
  exact factor_from_table (bits:=bits) (mods:=mods) (by decide)
    (by
      have hrow := List.all_eq_true.mp table z (List.mem_range.mpr hmax)
      rw [prime_passes_trial hprime] at hrow
      simpa only [hmin, decide_true, Bool.true_and, if_true] using hrow)


private theorem extract_prime (m : ℕ) (hm : m%3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p%3=2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have hpm := Nat.minFac_dvd m
    have h0 : m.minFac%3 ≠ 0 := by
      intro h
      have := (Nat.dvd_of_mod_eq_zero h).trans hpm
      omega
    by_cases h2 : m.minFac%3 = 2
    · exact ⟨_,hp,hpm,h2⟩
    · have h1 : m.minFac%3 = 1 := by omega
      obtain ⟨v, hv⟩ := hpm
      have hv2 : v%3 = 2 := by
        have x : (m.minFac*v)%3 = 2 := hv ▸ hm
        rw [Nat.mul_mod,h1] at x
        omega
      have hvlt : v < m := by
        have := hp.two_le
        have : 0<v := by omega
        nlinarith
      obtain ⟨p,hp,hdiv,hmod⟩ := ih v hvlt hv2
      exact ⟨p,hp,hv ▸ hdiv.trans (dvd_mul_left _ _),hmod⟩

/-- Every odd multiple of a covered seed remains forbidden. -/
theorem exclude_seed {z e d : ℕ}
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+z^e → p%3 ≠ 2)
    (hw : ∃ m : ℕ, m%2 = 1 ∧ m%3 = 2 ∧ m ∣ z^d+1)
    (t : ℕ) (ht : Odd t) : e ≠ d*t := by
  rintro rfl
  obtain ⟨m,hm,h3,hd⟩ := hw
  obtain ⟨p,hp,hpm,hp3⟩ := extract_prime m h3
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hpm
    omega
  have hlift : z^d+1 ∣ z^(d*t)+1 := by
    simpa only [one_pow, pow_mul] using ht.nat_add_dvd_pow_add_pow (z^d) 1
  exact (hs p hp hp2 (by simpa only [Nat.add_comm 1] using hpm.trans (hd.trans hlift))) hp3


/-- A common prime-support obstruction for all three seed exponents. -/
theorem forbid_odd_multiple {z e d : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hzmax : z < 2100)
    (support : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+z^e → p%3 ≠ 2)
    (hd : d=17600 ∨ d=1724800 ∨ d=3449600) (t : ℕ) (ht : Odd t) : e ≠ d*t := by
  apply exclude_seed support _ t ht
  rcases hd with rfl | rfl | rfl
  · exact cover6 hz hz7 hzmax
  · exact cover7 hz hz7 hzmax
  · exact cover8 hz hz7 hzmax

end DyadicCover

namespace DyadicCover

/-- None of three complete classes of even exponents can occur anywhere
in the indicated prime interval. -/
theorem forbidden_unitary {n z d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z) (hzmax : z < 2100)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hd : d=17600 ∨ d=1724800 ∨ d=3449600) (t : ℕ) (ht : Odd t) :
    n.factorization z ≠ d*t := by
  obtain ⟨_,_,P,hP,E⟩ := GenericJoint.unitary_balance hn hz hz7 hu
  intro he
  have heven : Even (n.factorization z) := by
    rw [he]
    apply Even.mul_right
    rcases hd with rfl | rfl | rfl <;> decide
  exact forbid_odd_multiple hz hz7 hzmax
    (fun _ hp hp2 hdiv => CoreModThree.no_bad hz hz7 hP E heven hp hp2 hdiv)
    hd t ht he

end DyadicCover

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R3.DyadicCover.forbidden_unitary
