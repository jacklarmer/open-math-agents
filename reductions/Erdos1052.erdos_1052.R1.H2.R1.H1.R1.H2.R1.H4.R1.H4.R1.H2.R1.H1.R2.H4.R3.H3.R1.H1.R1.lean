import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1
import Mathlib

/-!
For binary exponent at least sixteen, the residual odd successor balance forces the
least prime divisor above 151 to be one of 223, 271, 433, and 577. The proof
bounds the contribution of the large primes by following successor divisibilities
down to endpoints and using each of 7, 19, and 31 at most once.

The graph argument follows Graham's successor chains, using the merged ancestor's
theorem `path_bound` and the small-prime core from pull request #55757.
-/

namespace OMA.SixResidual
open Finset

private theorem outside_small {p : ℕ} (h2 : p ≠ 2) (h17 : p ≠ 17)
    (hs : p ∉ ({3,5,7,19,31} : Finset ℕ)) :
    p ∉ ({2,3,5,7,17,19,31} : Finset ℕ) := by
  simp only [mem_insert,mem_singleton] at hs ⊢
  tauto

private theorem small_ne {p : ℕ} (hp : p ∈ ({3,5,7,19,31} : Finset ℕ)) :
    p ≠ 2 ∧ p ≠ 17 ∧ p ≤ 151 := by
  simp only [mem_insert,mem_singleton] at hp
  omega

set_option maxHeartbeats 1600000 in

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hlarge : ∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,17,19,31} : Finset ℕ) → 151 < p) :
    let a := padicValNat 2 n
    let e := n.factorization 17
    let Q := n.primeFactors.filter (fun p => 151 < p)
    4096*(1+2^a)*(1+17^e)*(∏ p ∈ Q, (p+1)) =
      2^a*17^e*4123*(∏ p ∈ Q, p) := by
  classical
  let Q := n.primeFactors.filter (fun p => 151 < p)
  let S : Finset ℕ := {3,5,7,19,31}
  change 4096*(1+2^padicValNat 2 n)*(1+17^n.factorization 17)*(∏ p ∈ Q, (p+1)) =
      2^padicValNat 2 n*17^n.factorization 17*4123*(∏ p ∈ Q, p)
  have nz := hn.2.ne'
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,nz⟩
  have hp17 : (17 : ℕ).Prime := by decide
  have h17 := mem hp17 ((dvd_pow_self 17 two_ne_zero).trans ((hS 17).mpr rfl).2.2)
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h17 : p ≠ 17) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have epos := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact h17 ((hS p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
  have m5 := mem (by decide : Nat.Prime 5) h5
  have m7 := mem (by decide : Nat.Prime 7) h7
  have m19 := mem (by decide : Nat.Prime 19) h19
  have m31 := mem (by decide : Nat.Prime 31) h31
  have d6 := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) m5
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, simple _ m5 (by decide) (by decide)] at d6
  norm_num at d6
  have m3 := mem Nat.prime_three (Nat.dvd_of_mul_dvd_mul_left
    (by decide : 0 < 2) (show 2*3 ∣ 2*n from d6))
  have small (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors := by
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
  have sep : Disjoint S Q := by
    refine Finset.disjoint_left.mpr fun p hs hq => ?_
    have hi := (Finset.mem_filter.mp hq).2
    exact (Nat.not_lt_of_ge (small_ne hs).2.2) hi
  have decomp : (n.primeFactors.erase 2).filter (fun p => ¬p ∈ ({17} : Finset ℕ)) = S ∪ Q := by
    ext p
    simp only [mem_filter, mem_erase, mem_singleton, mem_union, Q]
    constructor
    · rintro ⟨⟨h2,hp⟩,h17⟩
      by_cases hs : p ∈ S
      · exact Or.inl hs
      · exact Or.inr ⟨hp,hlarge p hp (outside_small h2 h17 hs)⟩
    · rintro (hs | ⟨hp,hi⟩)
      · exact ⟨⟨(small_ne hs).1, small _ hs⟩,(small_ne hs).2.1⟩
      · exact ⟨⟨Nat.ne_of_gt (lt_trans (by decide : 2 < 151) hi),hp⟩,
            Nat.ne_of_gt (lt_trans (by decide : 17 < 151) hi)⟩
  have E := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h17 (by decide) simple).2
  rw [decomp,prod_union sep,prod_union sep,Nat.factorization_def n Nat.prime_two,pow_succ] at E
  have splus : (∏ p ∈ S, (p+1)) = 122880 := by decide
  have sbase : (∏ p ∈ S, p) = 61845 := by decide
  rw [splus,sbase] at E
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 30)
  convert E using 1 <;> ring

theorem large_dvd {Q : Finset ℕ} {a e : ℕ}
    (h : 4096*(1+2^a)*(1+17^e)*(∏ p ∈ Q, (p+1)) = 2^a*17^e*4123*(∏ p ∈ Q, p)) :
    (∏ p ∈ Q, (p+1)) ∣ 2^a*17^e*4123*(∏ p ∈ Q, p) := by
  rw [← h]
  exact dvd_mul_left _ _

theorem deficit {a e A B : ℕ} (ha : 16 ≤ a) (he : 4 ≤ e) (hb : 0 < B)
    (balance : 4096*(1+2^a)*(1+17^e)*A = 2^a*17^e*4123*B) :
    (13:ℚ)/2000 < 1 - (B:ℚ)/A := by
  have hx : (65536:ℕ) ≤ 2^a := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hy : (83521:ℕ) ≤ 17^e := by
    exact Nat.pow_le_pow_right (by decide : 0 < 17) he
  have hA : 0 < A := by
    by_contra! hz
    have : A = 0 := by omega
    rw [this, mul_zero] at balance
    exact (by positivity : 0 < 2^a*17^e*4123*B).ne balance
  have bound : 2000 * 4096 * (1+2^a) * (1+17^e) < 1987 * (2^a) * (17^e) * 4123 := by
    have hx' : 65536*(1+2^a) ≤ 65537*2^a := by omega
    have hy' : 83521*(1+17^e) ≤ 83522*17^e := by omega
    have hh := Nat.mul_le_mul hx' hy'
    have hp : 0 < 2^a*17^e := by positivity
    nlinarith only [hh,hp]
  have final : 2000*B < 1987*A := by
    have product := Nat.mul_lt_mul_of_pos_right bound hA
    apply Nat.lt_of_mul_lt_mul_left (a := 2^a*17^e*4123)
    calc 2^a*17^e*4123*(2000*B) = 2000*(2^a*17^e*4123*B) := by ring
         _ < _ := by rw [←balance]; ring_nf at product ⊢; exact product
  have cast : (2000 : ℚ)*B < 1987*A := by exact_mod_cast final
  have pos : (0:ℚ) < A := by exact_mod_cast hA
  rw [sub_eq_add_neg]
  have hfrac : (B:ℚ)/A < 1987/2000 := (div_lt_iff₀ pos).mpr (by linarith)
  linarith

theorem large_deficit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : 16 ≤ padicValNat 2 n) (he : n.factorization 17 % 256 = 0)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hlarge : ∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,17,19,31} : Finset ℕ) → 151 < p) :
    let Q := n.primeFactors.filter (fun p => 151 < p)
    13/2000 < 1 - (∏ p ∈ Q, (p:ℚ))/(∏ p ∈ Q, ((p:ℚ)+1)) := by
  classical
  let Q := n.primeFactors.filter (fun p => 151 < p)
  have ep := (show (17:ℕ).Prime by decide).pow_dvd_iff_le_factorization hn.2.ne' |>.mp
    ((hS 17).mpr rfl).2.2
  have nonzero : 0 < ∏ p ∈ Q, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have result := deficit ha (show 4 ≤ n.factorization 17 by omega) nonzero
    (balance hn hS h5 h7 h19 h31 hlarge)
  push_cast at result
  exact result

end OMA.SixResidual

namespace OMA.Supplier17
open Finset

/-- Every prime divisor of a large successor is a base prime or a smaller large prime. -/
theorem supplier_grammar {Q : Finset ℕ} {a e : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
    (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q, p))
    {p q : ℕ} (hp : p ∈ Q) (hq : q.Prime) (hd : q ∣ p+1) :
    q ∈ ({2,7,17,19,31} : Finset ℕ) ∨ (q ∈ Q ∧ q < p) := by
  have all := hd.trans ((Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hp).trans ledger)
  rcases hq.dvd_mul.mp all with small | large
  · left
    rcases hq.dvd_mul.mp small with powers | small
    · rcases hq.dvd_mul.mp powers with pow2 | pow17
      · have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow pow2)
        simp [eq]
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow pow17)
        simp [eq]
    · rw [show (4123:ℕ) = 7*19*31 by decide] at small
      rcases hq.dvd_mul.mp small with d | d
      · rcases hq.dvd_mul.mp d with d | d
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp d
          simp [eq]
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 19)).mp d
          simp [eq]
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 31)).mp d
        simp [eq]
  · obtain ⟨r,hr,div⟩ := (hq.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp large
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hQ r hr).1).mp div
    subst r
    refine Or.inr ⟨hr,?_⟩
    obtain ⟨k,hk⟩ := hd
    have oddp := (hQ p hp).1.odd_of_ne_two (by have := (hQ p hp).2; omega)
    have oddq := hq.odd_of_ne_two (by have := (hQ q hr).2; omega)
    have big : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> (simp_all [Odd]; try omega)
    have := Nat.mul_le_mul_left q big
    have := hq.two_le
    omega

theorem supplier_mod_three {Q : Finset ℕ} {a e : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
    (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q, p))
    {p : ℕ} (hp : p ∈ Q) : p % 3 = 1 := by
  have d0 : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hp).1).mp h
    have := (hQ p hp).2
    omega
  have dp : ¬3 ∣ p+1 := by
    intro h
    rcases supplier_grammar hQ ledger hp Nat.prime_three h with small | large
    · exact (by decide : 3 ∉ ({2,7,17,19,31} : Finset ℕ)) small
    · have := (hQ 3 large.1).2; omega
  omega

/-- Each of the three remaining base labels can occur at most once over the whole successor product. -/
theorem supplier_small_ledger {Q : Finset ℕ} {a e q : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
    (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q, p))
    (small : q ∈ ({7,19,31} : Finset ℕ)) :
    (∑ p ∈ Q, (p+1).factorization q) ≤ 1 := by
  have cases : q=7 ∨ q=19 ∨ q=31 := by simpa using small
  have pq : q.Prime := by rcases cases with rfl | rfl | rfl <;> decide
  have q151 : q ≤ 151 := by rcases cases with rfl | rfl | rfl <;> decide
  have no : ¬q ∣ ∏ p ∈ Q,p := by
    intro d
    obtain ⟨p,hp,d⟩ := (pq.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq pq (hQ p hp).1).mp d
    have := (hQ p hp).2; omega
  have p0 : (∏ p ∈ Q,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hQ p hp).1.ne_zero
  have right : 2^a * 17^e * 4123 * (∏ p ∈ Q,p) ≠ 0 := by positivity
  have h := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p) right).mpr ledger q
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity) p0,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,add_zero,
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply] at h
  have v2 : (2^a).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d)
    omega
  have v17 : (17^e).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 17)).mp (pq.dvd_of_dvd_pow d)
    omega
  have v : (4123:ℕ).factorization q ≤ 1 := by
    by_contra! upper
    have dv := (pq.pow_dvd_iff_le_factorization (by decide : (4123:ℕ) ≠ 0)).mpr
      (show 2 ≤ (4123:ℕ).factorization q by omega)
    rcases cases with rfl | rfl | rfl <;> norm_num at dv
  rw [v2,v17,zero_add,zero_add] at h
  exact h.trans v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem first_large_six {Q : Finset ℕ} {a e p : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
    (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q, p))
    (hp : p ∈ Q) (first : ∀ q ∈ Q, p ≤ q) (bound : p < 1000) : p ∈ ({223,271,433,577,607,991} : Finset ℕ) := by
  let sieve : List ℕ := [5,11,13,23,29,41,43,47,53,61,67,71,79,83,97,103,131,137,139,
  157,173,197,199,211,227,229,271,307,331,337,367,379,439,499]
  have sieve_labels : ∀ q ∈ sieve, q.Prime ∧ q ∉ ({2,7,17,19,31} : Finset ℕ) := by
    dsimp only [sieve]
    decide
  let candidates := (Finset.range 1000).filter fun p =>
    151 < p ∧ p % 3 = 1 ∧ p.Prime ∧ (∀ q ∈ sieve, ¬q ∣ p+1) ∧
      ¬7^2 ∣ p+1 ∧ ¬19^2 ∣ p+1 ∧ ¬31^2 ∣ p+1
  have candidates_exact : candidates = ({223,271,433,577,607,991} : Finset ℕ) := by
    dsimp only [candidates,sieve]
    decide
  have base : (p+1).primeFactors ⊆ ({2,7,17,19,31} : Finset ℕ) := by
    intro q hq
    have ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact (supplier_grammar hQ ledger hp pr hd).resolve_right (fun l => l.2.not_ge (first q l.1))
  have sq {q : ℕ} (hq : q ∈ ({7,19,31} : Finset ℕ)) (pr : q.Prime) : ¬ q^2 ∣ p+1 := by
    intro d
    have s := supplier_small_ledger hQ ledger hq
    have lo := (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp d
    change 2 ≤ (p+1).factorization q at lo
    have h := Finset.single_le_sum (f := fun p : ℕ => (p+1).factorization q) (fun _ _ => Nat.zero_le _) hp
    omega
  rw [← candidates_exact]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound,(hQ p hp).2,
    supplier_mod_three hQ ledger hp,(hQ p hp).1,(fun q hq hd => (sieve_labels q hq).2
      (base (Nat.mem_primeFactors.mpr ⟨(sieve_labels q hq).1,hd,Nat.succ_ne_zero p⟩))),
    sq (by decide) (by decide),sq (by decide) (by decide),sq (by decide) (by decide)⟩

theorem supplier_large_ledger {Q : Finset ℕ} {a e q : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
    (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q, p))
    (hq : q ∈ Q) : (∑ p ∈ Q, (p+1).factorization q) ≤ 1 := by
  have pq := (hQ q hq).1
  have hi := (hQ q hq).2
  have p0 : (∏ p ∈ Q,p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hQ p hp).1.ne_zero
  have right : 2^a * 17^e * 4123 * (∏ p ∈ Q,p) ≠ 0 := by positivity
  have h := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p) right).mpr ledger q
  have zero : ¬q ∣ 2^a * 17^e * 4123 := by
    intro hd
    rcases pq.dvd_mul.mp hd with d|d
    · rcases pq.dvd_mul.mp d with d|d
      · have eq := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d); omega
      · have eq := (Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 17)).mp (pq.dvd_of_dvd_pow d); omega
    · rw [show (4123:ℕ)=7*19*31 by decide] at d
      rcases pq.dvd_mul.mp d with d|d
      · rcases pq.dvd_mul.mp d with d|d
        · have := Nat.le_of_dvd (by decide : 0<7) d; omega
        · have := Nat.le_of_dvd (by decide : 0<19) d; omega
      · have := Nat.le_of_dvd (by decide : 0<31) d; omega
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity) p0,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd zero,zero_add,
    Nat.factorization_prod_apply (fun p hp => (hQ p hp).1.ne_zero)] at h
  have val := Finset.sum_eq_single_of_mem q hq (f:=fun p : ℕ => p.factorization q) (by
    intro p hp hne
    exact Nat.factorization_eq_zero_of_not_dvd (fun d => hne ((Nat.prime_dvd_prime_iff_eq pq (hQ p hp).1).mp d).symm))
  simpa only [val,pq.factorization_self] using h

theorem supplier_unique {Q : Finset ℕ} {a e q : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
    (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q, p))
    (hq : q ∈ Q ∨ q ∈ ({7,19,31} : Finset ℕ))
    {p r : ℕ} (hp : p ∈ Q) (hr : r ∈ Q) (dp : q ∣ p+1) (dr : q ∣ r+1) : p=r := by
  have pq : q.Prime := by
    rcases hq with h|h
    · exact (hQ q h).1
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> decide
  have cap := hq.elim (supplier_large_ledger hQ ledger) (supplier_small_ledger hQ ledger)
  by_contra ne
  have sub : ({p,r} : Finset ℕ) ⊆ Q := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have both := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun s : ℕ => (s+1).factorization q) sub (by simp)
  rw [Finset.sum_pair ne] at both
  have posp : 0 < (p+1).factorization q := pq.factorization_pos_of_dvd (Nat.succ_ne_zero p) dp
  have posr : 0 < (r+1).factorization q := pq.factorization_pos_of_dvd (Nat.succ_ne_zero r) dr
  omega

/-- Every endpoint has a dyadic power, a power of 17 and a squarefree subset of the three distinct base labels. -/
theorem supplier_endpoint_shape {Q : Finset ℕ} {a e p : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
    (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q, p))
    (hp : p ∈ Q) (endpoint : ∀ q ∈ Q, ¬q ∣ p+1) :
    0 < (p+1).factorization 2 ∧ p+1 = 2^(p+1).factorization 2 *
      (17^(p+1).factorization 17 * (∏ c ∈ (({7,19,31} : Finset ℕ).filter (fun c => c ∣ p+1)),c)) := by
  have hi := (hQ p hp).2
  obtain ⟨k,hk⟩ := (hQ p hp).1.odd_of_ne_two (by omega)
  have even : 2 ∣ p+1 := ⟨k+1,by omega⟩
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even,?_⟩
  have cover : (p+1).primeFactors ⊆ insert 2 (insert 17 ((({7,19,31} : Finset ℕ).filter (fun c => c ∣ p+1)))) := by
    intro c hc
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hc
    have h := (supplier_grammar hQ ledger hp pr hd).resolve_right (fun l => endpoint c l.1 hd)
    simp only [mem_insert,mem_singleton] at h
    simp only [mem_insert,mem_filter,mem_singleton]
    tauto
  have expand := Finset.prod_subset (f:=fun c => c^(p+1).factorization c) cover (by
    intro c _ out
    have vz : (p+1).factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using out
    simp [vz])
  have fac {c : ℕ} (hc : c ∈ (({7,19,31} : Finset ℕ).filter (fun c => c ∣ p+1))) : (p+1).factorization c = 1 := by
    obtain ⟨sm,d⟩ := mem_filter.mp hc
    have pr : c.Prime := by
      simp only [mem_insert,mem_singleton] at sm
      rcases sm with rfl | rfl | rfl <;> decide
    have lower : 1 ≤ (p+1).factorization c := pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) d
    exact le_antisymm ((Finset.single_le_sum (f:=fun s : ℕ => (s+1).factorization c)
      (fun _ _ => Nat.zero_le _) hp).trans (supplier_small_ledger hQ ledger sm)) lower
  calc
    p+1 = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans expand
    _ = _ := by
      rw [Finset.prod_insert (by simp),Finset.prod_insert (by simp)]
      congr 2
      exact Finset.prod_congr rfl fun c hc => by simp [fac hc]

end OMA.Supplier17

namespace OMA.Supplier17.Four


theorem le_two :
    let fourCoeff (p : ℕ) : ℚ :=
      if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
      if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
    ∀ (p : ℕ),
    fourCoeff p ≤ 2 := by
  let fourCoeff (p : ℕ) : ℚ :=
    if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
    if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
  have reduced (p : ℕ) : fourCoeff p ≤ 2 := by
    unfold fourCoeff; split_ifs <;> norm_num
  exact @reduced

theorem nonneg :
    let fourCoeff (p : ℕ) : ℚ :=
      if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
      if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
    let fourPrice (p : ℕ) : ℚ := fourCoeff p/(p+1)
    ∀ (p : ℕ),
    0 ≤ fourPrice p := by
  let fourCoeff (p : ℕ) : ℚ :=
    if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
    if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
  let fourPrice (p : ℕ) : ℚ := fourCoeff p/(p+1)
  have reduced (p : ℕ) : 0 ≤ fourPrice p := by
    unfold fourPrice fourCoeff; split_ifs <;> positivity
  exact @reduced

private theorem coarse :
    let fourCoeff (p : ℕ) : ℚ :=
      if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
      if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
    let fourPrice (p : ℕ) : ℚ := fourCoeff p/(p+1)
    ∀ {p t k : ℕ} (_hk : 0<k) (_h : k*p ≤ t+1),
    (p:ℚ)*fourPrice t ≤ 2/k := by
  let fourCoeff (p : ℕ) : ℚ :=
    if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
    if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
  let fourPrice (p : ℕ) : ℚ := fourCoeff p/(p+1)
  have reduced {p t k : ℕ} (hk : 0<k) (h : k*p ≤ t+1) : (p:ℚ)*fourPrice t ≤ 2/k := by
    have kt : (k:ℚ)*p ≤ t+1 := by exact_mod_cast h
    have kq : (0:ℚ) < k := by exact_mod_cast hk
    unfold fourPrice
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) kq]
    have pc := mul_le_mul_of_nonneg_left (le_two t) (show (0:ℚ)≤p by positivity)
    nlinarith [mul_le_mul_of_nonneg_right pc kq.le]
  exact @reduced

private theorem multiplier {p t : ℕ} (pm : p%3=1) (po : p%2=1) (tm : t%3=1) (to' : t%2=1)
    (d : p ∣ t+1) : ∃ k, t+1=p*k ∧ k%6=2 := by
  obtain ⟨k,eq⟩ := d
  have m2 := congrArg (· % 2) eq
  have m3 := congrArg (· % 3) eq
  simp only [Nat.mul_mod,po,pm,one_mul,Nat.mod_mod] at m2 m3
  exact ⟨k,eq,by omega⟩

set_option maxHeartbeats 800000 in

theorem step :
    let fourCoeff (p : ℕ) : ℚ :=
      if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
      if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
    let fourPrice (p : ℕ) : ℚ := fourCoeff p/(p+1)
    ∀ {p t : ℕ} (_pm : p%3=1) (_po : p%2=1) (_tm : t%3=1) (_to' : t%2=1)
        (_prime : t.Prime) (_d : p∣t+1),
    1+(p:ℚ)*fourPrice t ≤ fourCoeff p := by
  let fourCoeff (p : ℕ) : ℚ :=
    if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
    if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
  let fourPrice (p : ℕ) : ℚ := fourCoeff p/(p+1)
  have reduced {p t : ℕ} (pm : p%3=1) (po : p%2=1) (tm : t%3=1) (to' : t%2=1)
      (prime : t.Prime) (d : p∣t+1) : 1+(p:ℚ)*fourPrice t ≤ fourCoeff p := by
    obtain ⟨k,hk,kr⟩ := multiplier pm po tm to' d
    have bound (j : ℕ) (hj : 0<j) (hj' : j≤k) :=
      coarse (p:=p) (t:=t) hj (by simpa [hk,mul_comm] using Nat.mul_le_mul_right p hj')
    have basic := bound 2 (by decide) (by omega)
    unfold fourCoeff
    split_ifs with h h h h
    · subst p
      by_cases first : k=2
      · have : t=1213 := by omega
        subst t; norm_num [fourPrice,fourCoeff]
      · have := bound 8 (by decide) (by omega); linarith
    · rcases h with rfl|rfl
      all_goals
        have far : 14≤k := by
          by_contra! low
          have : k=2 ∨ k=8 := by omega
          rcases this with rfl|rfl <;> norm_num at hk <;>
            obtain rfl : t = _ := Nat.succ.inj hk <;> norm_num at prime
        have := bound 14 (by decide) far; linarith
    · rcases h with rfl|rfl|rfl
      all_goals
        have far : 8≤k := by
          by_contra! low
          have : k=2 := by omega
          subst k; norm_num at hk
          obtain rfl : t = _ := Nat.succ.inj hk
          norm_num at prime
        have := bound 8 (by decide) far; linarith
    · subst p
      by_cases first : k=2
      · have : t=16381 := by omega
        subst t; norm_num [fourPrice,fourCoeff]
      · have := bound 8 (by decide) (by omega); linarith
    · linarith
  exact @reduced

end OMA.Supplier17.Four

namespace Supplier17.PureGridFour
open Finset

private theorem geometric (s : Finset ℕ) (b : ℚ) (hb : 1 < b) (k : ℕ)
    (hs : ∀ i ∈ s, k ≤ i) : (∑ i ∈ s, 1 / b^i) ≤ (b / (b-1)) / b^k := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b-1 := by linarith
  induction s using Finset.induction_on_min generalizing k with
  | empty => simp only [Finset.sum_empty]; positivity
  | insert a s lt ih =>
    have ha : a ∉ s := fun hh => (lt a hh).false
    have low := hs a (Finset.mem_insert_self ..)
    rw [Finset.sum_insert ha]
    calc
      1/b^a + ∑ i ∈ s, 1/b^i ≤ 1/b^a + (b/(b-1))/b^(a+1) :=
        add_le_add_right (ih (a+1) (fun i hi => lt i hi)) _
      _ = (b/(b-1))/b^a := by
        rw [pow_succ]
        field_simp [hb0.ne',hb1.ne']
        ring
      _ ≤ (b/(b-1))/b^k := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hb.le low)


theorem tail (T : Finset (ℕ × ℕ)) (hT : ∀ x ∈ T, 1 ≤ x.1 ∧ (x.2=0 → 17≤x.1) ∧
    (x.2=1 → 13≤x.1) ∧ (x.2=2 → 9≤x.1) ∧ (x.2=3 → 5≤x.1)) :
    (∑ x ∈ T, (2:ℚ)/(2^x.1 * 17^x.2)) ≤
      4/131072 + 4/139264 + 4/147968 + 4/157216 + 17/(8*83521) := by
  let cut (j : ℕ) : ℕ := if j=0 then 17 else if j=1 then 13 else if j=2 then 9 else if j=3 then 5 else 1
  classical
  let J := T.image Prod.snd
  let U (j : ℕ) := T.filter (fun x => x.2=j)
  let cost (j : ℕ) : ℚ := 4 / (2^cut j * 17^j)
  have row (j : ℕ) : (∑ x ∈ U j, (2:ℚ)/(2^x.1*17^x.2)) ≤ cost j := by
    have inj : Set.InjOn (fun x : ℕ × ℕ => x.1) ((U j : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro u hu v hv he
      exact Prod.ext he ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    let I := (U j).image Prod.fst
    have low : ∀ i ∈ I, cut j ≤ i := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨xt,xe⟩ := mem_filter.mp hx
      obtain ⟨a,b,c,d,e⟩ := hT x xt
      rw [←xe]
      unfold cut
      split_ifs <;> aesop
    have sum_eq : (∑ x ∈ U j, (2:ℚ)/(2^x.1*17^x.2)) =
        ((2:ℚ)/17^j)* ∑ i ∈ I, (1:ℚ)/2^i := by
      rw [Finset.mul_sum, Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro x hx
      have eq := (mem_filter.mp hx).2
      rw [eq]
      ring
    rw [sum_eq]
    calc
      _ ≤ ((2:ℚ)/17^j) * ((2/(2-1)) / 2^cut j) :=
        mul_le_mul_of_nonneg_left (geometric I 2 (by norm_num) (cut j) low) (by positivity)
      _ = cost j := by dsimp [cost]; norm_num; ring
  have small : ∑ j ∈ J.filter (· < 4), cost j ≤ 4/131072 + 4/139264 + 4/147968 + 4/157216 := by
    calc _ ≤ ∑ j ∈ range 4, cost j := Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => mem_range.mpr (mem_filter.mp hj).2) (fun j _ _ => by dsimp [cost]; positivity)
         _ = _ := by norm_num [Finset.sum_range_succ,cost,cut]
  let B := J.filter (fun j => ¬j<4)
  have large : ∑ j ∈ B, cost j ≤ (17:ℚ)/(8*83521) := by
    have lo : ∀ j ∈ B, 4 ≤ j := fun _ hj => Nat.le_of_not_gt (mem_filter.mp hj).2
    have heq : (∑ j ∈ B, cost j) = 2 * (∑ j ∈ B, (1:ℚ)/17^j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have h := lo j hj
      have c : cut j = 1 := by unfold cut; split_ifs <;> omega
      dsimp [cost]
      rw [c]; ring
    rw [heq]
    calc _ ≤ 2*((17/(17-1):ℚ)/17^4) := mul_le_mul_of_nonneg_left
            (geometric B 17 (by norm_num) 4 lo) (by norm_num)
         _ = _ := by norm_num
  calc
    _ = ∑ j ∈ J, ∑ x ∈ U j,(2:ℚ)/(2^x.1*17^x.2) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem Prod.snd) _).symm
    _ ≤ ∑ j ∈ J, cost j := sum_le_sum fun j _ => row j
    _ = _ := (sum_filter_add_sum_filter_not J (· < 4) cost).symm
    _ ≤ _ := add_le_add small large

end Supplier17.PureGridFour

namespace OMA.Supplier17
open Finset

private theorem four_pure_small {p i j : ℕ} (pp : p.Prime) (lo : 578 ≤ p) (hi : p < 131072)
    (hi0 : 1 ≤ i) (eq : p+1 = 2^i * 17^j) : p ∈ ({1087,2311,8191,78607,131071} : Finset ℕ) := by
  have ib : i < 18 := by
    by_contra! h
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hs := Nat.le_mul_of_pos_right (2^i) (by positivity : 0 < 17^j)
    norm_num at hl
    omega
  have jb : j < 5 := by
    by_contra! h
    have hl := Nat.pow_le_pow_right (by decide : 0 < 17) h
    have hs := Nat.le_mul_of_pos_left (17^j) (by positivity : 0 < 2^i)
    norm_num at hl
    omega
  let test (u : ℕ) := [3,7,13,19,23,43,71,179].all fun d : ℕ => decide (u%d≠0)
  have pass : test p = true := by
    apply List.all_eq_true.mpr
    intro d hd
    have cases : d=3 ∨ d=7 ∨ d=13 ∨ d=19 ∨ d=23 ∨ d=43 ∨ d=71 ∨ d=179 := by simpa using hd
    apply decide_eq_true
    intro h0
    have h := pp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h0)
    omega
  have tab : ∀ a : Fin 18, ∀ b : Fin 5,
      let u := 2^a.val*17^b.val-1
      1 ≤ a.val → 578 ≤ u → u < 131072 → test u = true →
        u ∈ ({1087,2311,8191,78607,131071} : Finset ℕ) := by decide +kernel
  have form : 2^i*17^j-1=p := by omega
  simpa only [form] using (tab ⟨i,ib⟩ ⟨j,jb⟩ hi0 (form ▸ lo) (form ▸ hi) (form ▸ pass))

private theorem four_grid_range {i j : ℕ} (hi : 1 ≤ i) (ht : 131072 ≤ 2^i*17^j) :
    1 ≤ i ∧ (j = 0 → 17 ≤ i) ∧ (j = 1 → 13 ≤ i) ∧ (j = 2 → 9 ≤ i) ∧ (j = 3 → 5 ≤ i) := by
  refine ⟨hi,?_,?_,?_,?_⟩
  all_goals intro e; subst j; by_contra! h
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 16 by omega)
    norm_num at ht this; omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 12 by omega)
    norm_num at ht this; omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 8 by omega)
    norm_num at ht this; omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ 4 by omega)
    norm_num at ht this; omega

theorem pure_four_deficit (w : ℕ → ℚ) (w2 : ∀ p, w p ≤ 2)
    (w1087 : w 1087 ≤ 8/7) (w8191 : w 8191 ≤ 13/8)
    (M : Finset ℕ) (pr : ∀ p ∈ M, p.Prime) (floor : ∀ p ∈ M, 578 ≤ p)
    (shape : ∀ p ∈ M, ∃ i j : ℕ, 1 ≤ i ∧ p+1=2^i*17^j) :
    ∑ p ∈ M, w p/((p:ℚ)+1) ≤ ((8/7)/1088 + 2/2312 + (13/8)/8192 + 2/78608 + 2/131072 + 4/131072 + 4/139264 + 4/147968 + 4/157216 + 17/(8*83521)) := by
  classical
  let smallFourPrice (p : ℕ) : ℚ := if p=1087 then 8/7 else if p=8191 then 13/8 else 2
  let small := M.filter (· < 131072)
  let large := M.filter (fun p => ¬p < 131072)
  have sm : small ⊆ ({1087,2311,8191,78607,131071} : Finset ℕ) := by
    intro p hp
    obtain ⟨pm,hi⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,j,hi0,e⟩ := shape p pm
    exact four_pure_small (pr p pm) (floor p pm) hi hi0 e
  have wp (p : ℕ) : w p ≤ smallFourPrice p := by
    unfold smallFourPrice
    split_ifs with h1 h2
    · simpa [h1] using w1087
    · simpa [h2] using w8191
    · exact w2 _
  have smsum : ∑ p ∈ small, w p/((p:ℚ)+1) ≤ (8/7)/1088+2/2312+(13/8)/8192+2/78608+2/131072 := calc
    _ ≤ ∑ p ∈ small, smallFourPrice p/((p:ℚ)+1) :=
      Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right (wp p) (by positivity)
    _ ≤ ∑ p ∈ ({1087,2311,8191,78607,131071} : Finset ℕ), smallFourPrice p/((p:ℚ)+1) :=
      Finset.sum_le_sum_of_subset_of_nonneg sm (by
        intro p _ _
        apply div_nonneg _ (by positivity)
        unfold smallFourPrice
        split_ifs <;> norm_num)
    _ = _ := by norm_num [Finset.sum_insert, Finset.sum_singleton,smallFourPrice]
  have rep : ∀ p : ℕ, ∃ x : ℕ × ℕ, p ∈ large → 1 ≤ x.1 ∧ p+1=2^x.1*17^x.2 := by
    intro p
    by_cases h : p ∈ large
    · obtain ⟨i,j,hi,e⟩ := shape p (Finset.mem_filter.mp h).1
      exact ⟨(i,j),fun _ => ⟨hi,e⟩⟩
    · exact ⟨(1,0),fun hp => (h hp).elim⟩
  choose coord hcoord using rep
  have lsum : (∑ p ∈ large, w p/((p:ℚ)+1)) ≤
      4/131072+4/139264+4/147968+4/157216+17/(8*83521) := calc
    _ ≤ ∑ p ∈ large, (2:ℚ)/((p:ℚ)+1) := Finset.sum_le_sum fun p _ =>
      div_le_div_of_nonneg_right (w2 p) (by positivity)
    _ = ∑ p ∈ large, (2:ℚ)/(2^(coord p).1*17^(coord p).2) := by
      apply Finset.sum_congr rfl
      intro p hp
      have e := (hcoord p hp).2
      have eq : (p:ℚ)+1 = 2^(coord p).1*17^(coord p).2 := by exact_mod_cast e
      rw [eq]
    _ = ∑ x ∈ large.image coord, (2:ℚ)/(2^x.1*17^x.2) := by
      symm
      apply Finset.sum_image
      intro p hp q hq e
      have ep := (hcoord p hp).2
      have eq := (hcoord q hq).2
      rw [e] at ep
      omega
    _ ≤ _ := by
      apply _root_.Supplier17.PureGridFour.tail
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hi,e⟩ := hcoord p hp
      have lt := (Finset.mem_filter.mp hp).2
      exact four_grid_range (j := (coord p).2) hi (by omega)
  rw [← Finset.sum_filter_add_sum_filter_not M (fun p => p < 131072)]
  linarith [smsum, lsum]

theorem four_deficit_lt : (11/7)/608 + (5/4)/992 + (5/4)/3584 + ((8/7)/1088 + 2/2312 + (13/8)/8192 + 2/78608 + 2/131072 + 4/131072 + 4/139264 + 4/147968 + 4/157216 + 17/(8*83521)) < (13/2000:ℚ) := by
  norm_num

end OMA.Supplier17

namespace OMA.Supplier17.Four
open Finset

set_option maxRecDepth 16000 in

private theorem window :
    let fourNextFloor (r : ℕ) : ℕ := if r=7 then 5735 else if r=19 then 774 else 1587
    let fourHead (r : ℕ) : ℕ := if r=7 then 3583 else if r=19 then 607 else 991
    ∀ F ∈ ({7,19,31}:Finset ℕ).powerset, F.Nonempty →
        ∀ a : Fin 13, ∀ j : Fin 4,
        let u := 2^a.val * 17^j.val * F.prod id - 1
        let r := F.sup id
        a.val>0 → 578≤u → u<fourNextFloor r → u.Prime → u=fourHead r := by
  let fourNextFloor (r : ℕ) : ℕ := if r=7 then 5735 else if r=19 then 774 else 1587
  let fourHead (r : ℕ) : ℕ := if r=7 then 3583 else if r=19 then 607 else 991
  have reduced : ∀ F ∈ ({7,19,31}:Finset ℕ).powerset, F.Nonempty →
      ∀ a : Fin 13, ∀ j : Fin 4,
      let u := 2^a.val * 17^j.val * F.prod id - 1
      let r := F.sup id
      a.val>0 → 578≤u → u<fourNextFloor r → u.Prime → u=fourHead r := by
    decide +kernel
  exact @reduced

theorem ordinary_price :
    let fourCoeff (p : ℕ) : ℚ :=
      if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
      if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
    let fourPrice (p : ℕ) : ℚ := fourCoeff p/(p+1)
    let fourLabelPrice (r : ℕ) : ℚ :=
      if r=7 then (5/4)/3584 else if r=19 then (11/7)/608 else (5/4)/992
    ∀ {F : Finset ℕ} {p a j : ℕ} (_sub : F ⊆ {7,19,31})
        (hF : F.Nonempty) (_prime : p.Prime) (_lo : 578 ≤ p) (_ha : 0 < a)
        (_shape : p+1 = 2^a * 17^j * (∏ r ∈ F,r)),
    fourPrice p ≤ fourLabelPrice (F.max' hF) := by
  let fourCoeff (p : ℕ) : ℚ :=
    if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
    if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
  let fourPrice (p : ℕ) : ℚ := fourCoeff p/(p+1)
  let fourLabelPrice (r : ℕ) : ℚ :=
    if r=7 then (5/4)/3584 else if r=19 then (11/7)/608 else (5/4)/992
  let fourNextFloor (r : ℕ) : ℕ := if r=7 then 5735 else if r=19 then 774 else 1587
  let fourHead (r : ℕ) : ℕ := if r=7 then 3583 else if r=19 then 607 else 991
  have reduced {F : Finset ℕ} {p a j : ℕ} (sub : F ⊆ {7,19,31})
      (hF : F.Nonempty) (prime : p.Prime) (lo : 578 ≤ p) (ha : 0 < a)
      (shape : p+1 = 2^a * 17^j * (∏ r ∈ F,r)) : fourPrice p ≤ fourLabelPrice (F.max' hF) := by
    let r := F.max' hF
    have rmem : r∈({7,19,31}:Finset ℕ) := sub (F.max'_mem hF)
    simp only [mem_insert,mem_singleton] at rmem
    change fourPrice p ≤ fourLabelPrice r
    by_cases low : p<fourNextFloor r
    · have bound : p<6000 := by
        rcases rmem with eq|eq|eq <;> simp [fourNextFloor,eq] at low <;> omega
      have pos : 0 < ∏ q∈F,q := Finset.prod_pos (fun q hq => by
        have := sub hq; simp only [mem_insert,mem_singleton] at this; omega)
      have b1 : 2^a ≤ p+1 := by rw [shape,mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
      have b2 : 17^j ≤ p+1 := by
        rw [shape]; exact (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a)).trans
          (Nat.le_mul_of_pos_right _ pos)
      have aa : a<13 := by
        by_contra! no; have := Nat.pow_le_pow_right (by decide : 0<2) no; norm_num at this; omega
      have jj : j<4 := by
        by_contra! no; have := Nat.pow_le_pow_right (by decide : 0<17) no; norm_num at this; omega
      have he : 2^a*17^j*F.prod id-1=p := by simp only [id_eq,←shape,Nat.add_sub_cancel]
      have hm : F.sup id = r := (Finset.sup'_eq_sup hF id).symm
      have cert := window F (mem_powerset.mpr sub) hF ⟨a,aa⟩ ⟨j,jj⟩
      simp only [he,hm] at cert
      have hit := cert ha lo low prime
      rcases rmem with eq|eq|eq <;> rw [hit,eq] <;> norm_num [fourHead,fourPrice,fourCoeff,fourLabelPrice]
    · have major : fourPrice p ≤ (2:ℚ)/(p+1) := div_le_div_of_nonneg_right (le_two p) (by positivity)
      apply major.trans
      have lh : (fourNextFloor r:ℚ) ≤ p := by exact_mod_cast (show fourNextFloor r≤p by omega)
      have pos : (0:ℚ) ≤ fourLabelPrice r := by unfold fourLabelPrice; split_ifs <;> norm_num
      have at_floor : (2:ℚ) ≤ fourLabelPrice r * ((fourNextFloor r:ℚ)+1) := by
        rcases rmem with eq|eq|eq <;> rw [eq] <;> norm_num [fourLabelPrice,fourNextFloor]
      apply (div_le_iff₀ (by positivity)).mpr
      exact at_floor.trans (mul_le_mul_of_nonneg_left (by linarith only [lh]) pos)
  exact @reduced

end OMA.Supplier17.Four

namespace OMA.Supplier17
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem weighted_union (L : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1) :
    1 - (∏ p ∈ L, (1-f p)) ≤ ∑ p ∈ L, f p := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert p L np ih =>
    have v (r : ℕ) (hr : r ∈ L) := h r (mem_insert_of_mem hr)
    have s := ih v
    have prod : (∏ r ∈ L, (1-f r)) ≤ 1 :=
      Finset.prod_le_one (fun r hr => sub_nonneg.mpr (v r hr).2)
        (fun r hr => by have := (v r hr).1; linarith)
    have pn := (h p (mem_insert_self ..)).1
    rw [prod_insert np,sum_insert np]
    nlinarith [mul_nonneg pn (sub_nonneg.mpr prod)]

theorem weighted_path_deficit :
    let endpoints (Q : Finset ℕ) := Q.filter (fun p => ∀ c ∈ Q, ¬ c ∣ p+1)
    ∀ (Q : Finset ℕ) (w : ℕ → ℚ)
        (hq : ∀ p ∈ Q, p.Prime ∧ 3 ≤ p)
        (unique : ∀ c ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, c ∣ p+1 → c ∣ r+1 → p=r)
        (bounds : ∀ p ∈ Q, 1 ≤ w p ∧ w p ≤ 2)
        (edge : ∀ c ∈ Q, ∀ p ∈ Q, c ∣ p+1 → 1+(c:ℚ)*(w p/(p+1)) ≤ w c),
    1 - (∏ p ∈ Q, (p:ℚ))/(∏ p ∈ Q, ((p:ℚ)+1)) ≤
          ∑ y ∈ endpoints Q, w y/((y:ℚ)+1) := by
  let endpoints (Q : Finset ℕ) := Q.filter (fun p => ∀ c ∈ Q, ¬ c ∣ p+1)
  have reduced (Q : Finset ℕ) (w : ℕ → ℚ)
      (hq : ∀ p ∈ Q, p.Prime ∧ 3 ≤ p)
      (unique : ∀ c ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, c ∣ p+1 → c ∣ r+1 → p=r)
      (bounds : ∀ p ∈ Q, 1 ≤ w p ∧ w p ≤ 2)
      (edge : ∀ c ∈ Q, ∀ p ∈ Q, c ∣ p+1 → 1+(c:ℚ)*(w p/(p+1)) ≤ w c) : 1 - (∏ p ∈ Q, (p:ℚ))/(∏ p ∈ Q, ((p:ℚ)+1)) ≤
        ∑ y ∈ endpoints Q, w y/((y:ℚ)+1) := by
    classical
    let g (p : ℕ) := if h : ∃ c ∈ Q, c ∣ p+1 then h.choose else 0
    let B (p : ℕ) : ℚ := ((p:ℚ)+1)/(p+1-w p)
    have notzero : 0 ∉ Q := fun h => by have := (hq 0 h).2; omega
    have child {p : ℕ} (h : g p ∈ Q) : g p ∣ p+1 := by
      by_cases ex : ∃ c ∈ Q, c ∣ p+1
      · simpa [g,ex] using ex.choose_spec.2
      · exact (notzero (by simpa [g,ex] using h)).elim
    have twice {p : ℕ} (hp : p ∈ Q) (hh : g p ∈ Q) : 2*g p ≤ p+1 :=
      two_mul_le (hq _ hh).1 (by have := (hq _ hh).2; omega)
        (hq p hp).1 (by have := (hq p hp).2; omega) (child hh)
    have L : Q.filter (fun q => g q ∉ Q) = endpoints Q := by
      ext p
      simp only [endpoints, mem_filter]
      apply and_congr_right
      intro _
      by_cases ex : ∃ c ∈ Q, c ∣ p+1
      · have neg : ¬ (∀ c ∈ Q, ¬c ∣ p+1) :=
          fun h => (h _ ex.choose_spec.1) ex.choose_spec.2
        simp [g,ex,ex.choose_spec.1,neg]
      · have allc : ∀ c ∈ Q, ¬ c ∣ p+1 := fun c hc hd => ex ⟨c,hc,hd⟩
        exact ⟨fun _ => allc, fun _ => by simpa [g,ex] using notzero⟩
    have pos {p : ℕ} (hp : p ∈ Q) : (0:ℚ) < p := by exact_mod_cast (hq p hp).1.pos
    have den {p : ℕ} (hp : p ∈ Q) : (0:ℚ) < (p:ℚ)+1-w p := by
      have sz : (3:ℚ) ≤ p := by exact_mod_cast (hq p hp).2
      linarith [(bounds p hp).2]
    have eq {p : ℕ} (hp : p ∈ Q) : 1+1/(p:ℚ) = ((p:ℚ)+1)/p := by
      field_simp [(pos hp).ne']
    have single (p : ℕ) (hp : p ∈ Q) : 1+1/(p:ℚ) ≤ B p := by
      rw [eq hp]
      exact div_le_div_of_nonneg_left (by positivity) (den hp) (by linarith [(bounds p hp).1])
    have grow {c p : ℕ} (hc : c ∈ Q) (hp : p ∈ Q) (hd : c ∣ p+1) :
        (1+1/(c:ℚ)) * B p ≤ B c := by
      have he := edge c hc p hp hd
      rw [← mul_div_assoc] at he
      have he' := (div_le_iff₀ (by positivity : 0 < (p:ℚ)+1)).mp
        (show (c:ℚ)*w p/(p+1) ≤ w c-1 by linarith)
      have hcp : ((p:ℚ)+1)*((c:ℚ)+1-w c) ≤ (c:ℚ)*((p:ℚ)+1-w p) := by nlinarith [he']
      rw [eq hc]
      dsimp [B]
      rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (pos hc) (den hp)) (den hc)]
      nlinarith [mul_le_mul_of_nonneg_left hcp (show 0 ≤ (c:ℚ)+1 by positivity)]
    have H := path_bound g B Q.card Q rfl (fun p hp => (hq p hp).1.pos)
      (fun p hp hh => by have := twice hp hh; have := (hq _ hh).2; omega)
      (fun p hp r hr hh e => unique _ hh p hp r hr (child hh) (e ▸ child (e ▸ hh)))
      single (fun p hp hh => grow hh hp (child hh))
    rw [L] at H
    have Hpos : 0 < ∏ p ∈ Q, (1+1/(p:ℚ)) := Finset.prod_pos (fun _ _ => by positivity)
    have hInv := (inv_le_inv₀ (Hpos.trans_le H) Hpos).mpr H
    have hinvL : (∏ p ∈ endpoints Q, B p)⁻¹ =
        ∏ p ∈ endpoints Q, (1-w p/((p:ℚ)+1)) := by
      rw [← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro p _
      simp only [B,inv_div]
      field_simp
    have hinvQ : (∏ p ∈ Q, (1+1/(p:ℚ)))⁻¹ =
        (∏ p ∈ Q, (p:ℚ))/(∏ p ∈ Q, ((p:ℚ)+1)) := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [eq hp,inv_div]
    rw [hinvL,hinvQ] at hInv
    apply (sub_le_sub_left hInv 1).trans (weighted_union _ _ ?_)
    intro p hp
    have pq : p ∈ Q := (mem_filter.mp hp).1
    have sz : (3:ℚ) ≤ p := by exact_mod_cast (hq p pq).2
    exact ⟨div_nonneg (by linarith [(bounds p pq).1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [(bounds p pq).2])⟩
  exact @reduced

end OMA.Supplier17

namespace OMA.Supplier17
open Finset

theorem weighted_endpoint_budget :
    let endpointLabels (p : ℕ) : Finset ℕ := ({7,19,31} : Finset ℕ).filter (fun c => c ∣ p+1)
    let endpoints (Q : Finset ℕ) := Q.filter (fun p => ∀ c ∈ Q, ¬ c ∣ p+1)
    ∀ {Q : Finset ℕ} {a e : ℕ} (C : ℚ)
        (price allowance : ℕ → ℚ) (apos : ∀ r, 0 ≤ allowance r)
        (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
        (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q,p))
        (charged : ∀ p ∈ endpoints Q, ∀ (ne : (endpointLabels p).Nonempty),
           price p ≤ allowance ((endpointLabels p).max' ne))
        (pure : ∀ M ⊆ endpoints Q, (∀ p ∈ M, ∃ i j : ℕ, 1 ≤ i ∧ p+1=2^i*17^j) →
          (∑ p ∈ M, price p) ≤ C),
    (∑ p ∈ endpoints Q, price p) ≤ allowance 7+allowance 19+allowance 31+C := by
  let endpointLabels (p : ℕ) : Finset ℕ := ({7,19,31} : Finset ℕ).filter (fun c => c ∣ p+1)
  let endpoints (Q : Finset ℕ) := Q.filter (fun p => ∀ c ∈ Q, ¬ c ∣ p+1)
  have reduced {Q : Finset ℕ} {a e : ℕ} (C : ℚ)
      (price allowance : ℕ → ℚ) (apos : ∀ r, 0 ≤ allowance r)
      (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
      (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q,p))
      (charged : ∀ p ∈ endpoints Q, ∀ (ne : (endpointLabels p).Nonempty),
         price p ≤ allowance ((endpointLabels p).max' ne))
      (pure : ∀ M ⊆ endpoints Q, (∀ p ∈ M, ∃ i j : ℕ, 1 ≤ i ∧ p+1=2^i*17^j) →
        (∑ p ∈ M, price p) ≤ C) : (∑ p ∈ endpoints Q, price p) ≤ allowance 7+allowance 19+allowance 31+C := by
    classical
    let L := endpoints Q
    have LQ : L ⊆ Q := Finset.filter_subset _ _
    let A := L.filter (fun p => (endpointLabels p).Nonempty)
    let M := L.filter (fun p => ¬(endpointLabels p).Nonempty)
    let tag (p : ℕ) := (endpointLabels p).sup id
    have tagged (p : ℕ) (hp : p ∈ A) : tag p ∈ ({7,19,31}:Finset ℕ) ∧ tag p ∣ p+1 ∧
        price p ≤ allowance (tag p) := by
      obtain ⟨hl,hn⟩ := mem_filter.mp hp
      have eq : tag p = (endpointLabels p).max' hn := (Finset.sup'_eq_sup hn id).symm
      rw [eq]
      obtain ⟨hsmall,hd⟩ := mem_filter.mp (Finset.max'_mem _ hn)
      exact ⟨hsmall,hd,charged p hl hn⟩
    have injection : Set.InjOn tag A := by
      intro p hp q hq eq
      exact supplier_unique hQ ledger (.inr (tagged p hp).1) (LQ (mem_filter.mp hp).1)
        (LQ (mem_filter.mp hq).1) (tagged p hp).2.1 (eq ▸ (tagged q hq).2.1)
    have total : (∑ p ∈ A, price p) ≤ allowance 7+allowance 19+allowance 31 := by
      calc
        _ ≤ ∑ p ∈ A, allowance (tag p) := sum_le_sum fun p hp => (tagged p hp).2.2
        _ = ∑ r ∈ A.image tag, allowance r := (Finset.sum_image (f:=allowance) injection).symm
        _ ≤ ∑ r ∈ ({7,19,31}:Finset ℕ), allowance r := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro r hr
            obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
            exact (tagged p hp).1
          · exact fun r _ _ => apos r
        _ = _ := by norm_num [Finset.sum_insert,add_assoc]
    have pureM (p : ℕ) (hp : p ∈ M) : ∃ i j : ℕ, 1 ≤ i ∧ p+1=2^i*17^j := by
      obtain ⟨hl,ne⟩ := mem_filter.mp hp
      obtain ⟨pos,shape⟩ := supplier_endpoint_shape hQ ledger (LQ hl) (mem_filter.mp hl).2
      dsimp only [endpointLabels] at ne
      exact ⟨_,_,pos,by simpa [Finset.not_nonempty_iff_eq_empty.mp ne] using shape⟩
    change (∑ p ∈ L, price p) ≤ _
    rw [←Finset.sum_filter_add_sum_filter_not L (fun p => (endpointLabels p).Nonempty)]
    exact add_le_add total (pure M (Finset.filter_subset _ _) pureM)
  exact @reduced

end OMA.Supplier17

namespace OMA.Supplier17
open Finset

theorem four_some_below :
    ∀ {Q : Finset ℕ} {a e : ℕ}
        (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
        (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q,p))
        (deficit : (13:ℚ)/2000 < 1-(∏ p ∈ Q, (p:ℚ))/(∏ p ∈ Q, ((p:ℚ)+1))),
    ∃ p ∈ Q, p < 578 := by
  let endpointLabels (p : ℕ) : Finset ℕ := ({7,19,31} : Finset ℕ).filter (fun c => c ∣ p+1)
  let endpoints (Q : Finset ℕ) := Q.filter (fun p => ∀ c ∈ Q, ¬ c ∣ p+1)
  let fourCoeff (p : ℕ) : ℚ :=
    if p=607 then 11/7 else if p=1213 ∨ p=1087 then 8/7 else
    if p=991 ∨ p=3583 ∨ p=16381 then 5/4 else if p=8191 then 13/8 else 2
  let fourPrice (p : ℕ) : ℚ := fourCoeff p/(p+1)
  let pureFourAllowance : ℚ :=
    (8/7)/1088 + 2/2312 + (13/8)/8192 + 2/78608 + 2/131072 +
    4/131072 + 4/139264 + 4/147968 + 4/157216 + 17/(8*83521)
  let fourLabelPrice (r : ℕ) : ℚ :=
    if r=7 then (5/4)/3584 else if r=19 then (11/7)/608 else (5/4)/992
  have reduced {Q : Finset ℕ} {a e : ℕ}
      (hQ : ∀ p ∈ Q, p.Prime ∧ 151 < p)
      (ledger : (∏ p ∈ Q, (p+1)) ∣ 2^a * 17^e * 4123 * (∏ p ∈ Q,p))
      (deficit : (13:ℚ)/2000 < 1-(∏ p ∈ Q, (p:ℚ))/(∏ p ∈ Q, ((p:ℚ)+1))) : ∃ p ∈ Q, p < 578 := by
    classical
    by_contra! high
    have prime (p : ℕ) (hp : p ∈ Q) := (hQ p hp).1
    have res (p : ℕ) (hp : p ∈ Q) := supplier_mod_three hQ ledger hp
    have odd (p : ℕ) (hp : p ∈ Q) : p%2=1 :=
      Nat.odd_iff.mp ((prime p hp).odd_of_ne_two (by have := (hQ p hp).2; omega))
    have cost : ∀ p ∈ Q, 1 ≤ fourCoeff p ∧ fourCoeff p ≤ 2 := by
      intro p _
      exact ⟨by unfold fourCoeff; split_ifs <;> norm_num,Four.le_two p⟩
    have path := weighted_path_deficit Q fourCoeff
      (fun p hp => ⟨prime p hp,by have := (hQ p hp).2; omega⟩)
      (fun _ hc _ hp _ hr => supplier_unique hQ ledger (.inl hc) hp hr) cost
      (fun c hc p hp hd => Four.step (res c hc) (odd c hc) (res p hp) (odd p hp) (prime p hp) hd)
    let L := endpoints Q
    have LQ : L ⊆ Q := Finset.filter_subset _ _
    have budget := weighted_endpoint_budget pureFourAllowance fourPrice fourLabelPrice (by
        intro r; unfold fourLabelPrice; split_ifs <;> norm_num)
      hQ ledger (by
        intro p hp ne
        obtain ⟨pos,shape⟩ := supplier_endpoint_shape hQ ledger (LQ hp) (mem_filter.mp hp).2
        exact Four.ordinary_price (F := endpointLabels p) (Finset.filter_subset _ _) ne (prime p (LQ hp))
          (high p (LQ hp)) pos (by simpa [mul_assoc] using shape)) (by
        intro M hM hm
        exact pure_four_deficit fourCoeff Four.le_two (by norm_num [fourCoeff]) (by norm_num [fourCoeff])
          M (fun p hp => prime p (LQ (hM hp))) (fun p hp => high p (LQ (hM hp))) hm)
    have cmp : fourLabelPrice 7 + fourLabelPrice 19 + fourLabelPrice 31 + pureFourAllowance <
        (13/2000:ℚ) := by norm_num [fourLabelPrice,pureFourAllowance]
    exact (not_lt_of_ge ((path.trans budget).trans cmp.le)) deficit
  exact @reduced

theorem least_large_prime_four :
    ∀ {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
        (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
        (ha : 16 ≤ padicValNat 2 n) (he : n.factorization 17 % 256 = 0)
        (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
        (hlarge : ∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,17,19,31} : Finset ℕ) → 151 < p),
    ∃ p ∈ n.primeFactors, p ∈ ({223,271,433,577}:Finset ℕ) ∧
          ∀ q ∈ n.primeFactors, 151 < q → p ≤ q := by
  let largeChoices : Finset ℕ := {223,271,433,577,607,991}
  have reduced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
      (ha : 16 ≤ padicValNat 2 n) (he : n.factorization 17 % 256 = 0)
      (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
      (hlarge : ∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,17,19,31} : Finset ℕ) → 151 < p) : ∃ p ∈ n.primeFactors, p ∈ ({223,271,433,577}:Finset ℕ) ∧
        ∀ q ∈ n.primeFactors, 151 < q → p ≤ q := by
    classical
    let Q := n.primeFactors.filter (fun p => 151 < p)
    have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 151 < p :=
      ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    have ledger := OMA.SixResidual.large_dvd (OMA.SixResidual.balance hn hS h5 h7 h19 h31 hlarge)
    have deficit := OMA.SixResidual.large_deficit hn hS ha he h5 h7 h19 h31 hlarge
    obtain ⟨r,hr,below⟩ := four_some_below hQ ledger deficit
    have ne : Q.Nonempty := ⟨r,hr⟩
    have hm := Q.min'_mem ne
    have ml (q : ℕ) (hq : q ∈ Q) : Q.min' ne ≤ q := Q.min'_le q hq
    have lt : Q.min' ne < 578 := (ml r hr).trans_lt below
    have six := first_large_six hQ ledger hm ml (by omega)
    refine ⟨Q.min' ne,(mem_filter.mp hm).1,?_,fun _ hp hb => ml _ (mem_filter.mpr ⟨hp,hb⟩)⟩
    simp only [largeChoices,mem_insert,mem_singleton] at six ⊢
    omega
  exact @reduced

end OMA.Supplier17

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H1_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → 31 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2, 3, 5, 7, 17, 19, 31} : Finset ℕ) → 151 < p) →
    223 ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, 151 < q → 223 ≤ q) → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → 31 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2, 3, 5, 7, 17, 19, 31} : Finset ℕ) → 151 < p) →
    271 ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, 151 < q → 271 ≤ q) → padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → 31 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2, 3, 5, 7, 17, 19, 31} : Finset ℕ) → 151 < p) →
    433 ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, 151 < q → 433 ≤ q) → padicValNat 2 n ≤ A

def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → ¬ 13 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 139 ≤ p ∧ 7 ∣ p + 1) →
    19 ∣ n → 31 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2, 3, 5, 7, 17, 19, 31} : Finset ℕ) → 151 < p) →
    577 ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, 151 < q → 577 ≤ q) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨b1,g1⟩ := h1
  obtain ⟨b2,g2⟩ := h2
  obtain ⟨b3,g3⟩ := h3
  obtain ⟨b4,g4⟩ := h4
  refine ⟨max 15 (max (max b1 b2) (max b3 b4)), ?_⟩
  intro n hn hs he hm hc h7 h5 h13 hd h19 h31 hl
  by_cases ha : 16 ≤ padicValNat 2 n
  · obtain ⟨p,hp,choice,hmin⟩ := OMA.Supplier17.least_large_prime_four hn hs ha he h5 h7 h19 h31 hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at choice
    rcases choice with rfl | rfl | rfl | rfl
    · have := g1 n hn hs he hm hc h7 h5 h13 hd h19 h31 hl hp hmin
      omega
    · have := g2 n hn hs he hm hc h7 h5 h13 hd h19 h31 hl hp hmin
      omega
    · have := g3 n hn hs he hm hc h7 h5 h13 hd h19 h31 hl hp hmin
      omega
    · have := g4 n hn hs he hm hc h7 h5 h13 hd h19 h31 hl hp hmin
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H3_R1_H1_R1
