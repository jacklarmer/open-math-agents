import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.ModEq

/-!
# Prime-power sieving for Erdős problem 396

The open eighteen-factor step asks for a block ending at `n` whose product
divides `Nat.centralBinom n`. This file gives necessary conditions that can
reject a candidate without factoring the entire central binomial coefficient.
It uses Kummer's carry count, also used in Justin Dehorty's witness search
(`https://github.com/jdehorty/erdos396`).
-/

namespace Erdos396PrimePowerSieve

open Finset Nat

private def carries (p n B : ℕ) : Finset ℕ :=
  (Ico 1 (B+1)).filter (fun j => p^j ≤ n % p^j + n % p^j)

private theorem carries_card {p n B : ℕ} [Fact p.Prime] (h : Nat.log p (2*n) ≤ B) :
    (carries p n B).card = padicValNat p (centralBinom n) := by
  rw [centralBinom_eq_two_mul_choose, two_mul]
  exact (padicValNat_choose' (by simpa only [← two_mul] using Nat.lt_succ_of_le h)).symm

/-- When two centers agree modulo `p^s`, the first `s` Kummer tests for
doubling them agree. Only the remaining base-`p` positions can add carries. -/
theorem carry_budget {p n i s : ℕ} (hp : p.Prime) (hin : i ≤ n)
    (heq : i ≡ n [MOD p^s]) :
    padicValNat p (centralBinom n) ≤
      padicValNat p (centralBinom i) + (Nat.log p (2*n) - s) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let B := Nat.log p (2*n)
  have hiB : Nat.log p (2*i) ≤ B := Nat.log_mono_right (by omega)
  have sub : carries p n B ⊆ carries p i B ∪ Ico (s+1) (B+1) := by
    intro j hj
    obtain ⟨hpos, hcarry⟩ := mem_filter.mp hj
    by_cases hjs : j ≤ s
    · have hmod : i % p^j = n % p^j := heq.of_dvd (pow_dvd_pow p hjs)
      exact mem_union_left _ (mem_filter.mpr ⟨hpos, by simpa only [hmod] using hcarry⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, (mem_Ico.mp hpos).2⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [carries_card (p:=p) (n:=n) (le_refl B), carries_card hiB, Nat.card_Ico] at bound
  simpa only [Nat.add_sub_add_right] using bound

private theorem block_factor {n i k : ℕ} (hi : i ≤ k) : n-i ∣ n.descFactorial (k+1) := by
  induction k with
  | zero =>
    obtain rfl : i=0 := by omega
    simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases h : i=k+1
    · rw [h]; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

/-- Full prime-power demand of a candidate block compared to the carry budget
of just one offset. This applies even to primes at most twice the block width. -/
theorem block_budget {p n k i s : ℕ} (hp : p.Prime) (hin : i ≤ n)
    (hd : p^s ∣ n-i) (hw : n.descFactorial (k+1) ∣ centralBinom n) :
    padicValNat p (n.descFactorial (k+1)) ≤
      padicValNat p (centralBinom i) + (Nat.log p (2*n) - s) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : n.descFactorial (k+1) ≠ 0 := fun h => (centralBinom_ne_zero n) (zero_dvd_iff.mp (h ▸ hw))
  have hpow : p^(padicValNat p (n.descFactorial (k+1))) ∣ n.descFactorial (k+1) :=
    (padicValNat_dvd_iff_le hz).mpr le_rfl
  exact ((padicValNat_dvd_iff_le (centralBinom_ne_zero n)).mp (hpow.trans hw)).trans
    (carry_budget hp hin ((Nat.modEq_iff_dvd' hin).mpr hd))

/-- Every sufficiently large prime power dividing a block term is at most
`sqrt(2*n)`, even when its underlying prime is much smaller than that bound. -/
theorem power_square_le {p n k i s : ℕ} (hp : p.Prime) (hi : i ≤ k) (hin : i < n)
    (hsmall : 2*i < p) (hd : p^s ∣ n-i) (hw : n.descFactorial (k+1) ∣ centralBinom n) :
    (p^s)^2 ≤ 2*n := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hval : padicValNat p (centralBinom i) = 0 := by
    have lt1 : Nat.log p (2*i) < 1 := Nat.log_lt_of_lt_pow' (by decide) (by simpa using hsmall)
    have hl : Nat.log p (2*i) = 0 := by omega
    have hc := carries_card (p:=p) (n:=i) (B:=0) hl.le
    simpa [carries] using hc.symm
  have demand := block_budget hp hin.le hd hw
  rw [hval, zero_add] at demand
  have hz : n.descFactorial (k+1) ≠ 0 := fun h => (centralBinom_ne_zero n) (zero_dvd_iff.mp (h ▸ hw))
  have hlow := (padicValNat_dvd_iff_le hz).mp (hd.trans (block_factor hi))
  have hsize := Nat.le_of_dvd (Nat.sub_pos_of_lt hin) hd
  have hs : s ≤ Nat.log p (2*n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
  rw [← pow_mul]
  exact Nat.pow_le_of_le_log (by omega) (by omega)

#print axioms carry_budget
#print axioms block_budget
#print axioms power_square_le

private theorem carry_of_odd_div {n d : ℕ} (hd : 0 < d) (hodd : Odd ((n+n)/d)) :
    d ≤ n%d+n%d := by
  by_contra! h
  have split : n+n = (n%d+n%d)+d*(n/d+n/d) := by
    rw [Nat.mul_add]
    have hn := Nat.mod_add_div n d
    omega
  rw [split, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt h, zero_add] at hodd
  obtain ⟨j, hj⟩ := hodd
  omega

/-- The least possible center passing the single-prime-power demand in a
prescribed small residue class. It need not pass the tests at other primes. -/
theorem least_center {p i s : ℕ} (hp : p.Prime) (ho : Odd p) (hs : 0 < s) (hi : 2*i < p) :
    IsLeast {n : ℕ | i ≤ n ∧ p^s ∣ n-i ∧ p^s ∣ centralBinom n}
      (p^s*((p^s+1)/2)+i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let P := p^s
  let q := (P+1)/2
  let n := P*q+i
  have hpP : p ≤ P := by simpa [P] using (Nat.pow_le_pow_right hp.pos (show 1 ≤ s by omega))
  have hq : 2*q = P+1 := by
    obtain ⟨w, hw⟩ := (ho.pow : Odd P)
    dsimp [q]; omega
  have pass : p^s ∣ centralBinom n := by
    let B := max (2*s) (Nat.log p (2*n))
    have sub : Ico (s+1) (2*s+1) ⊆ carries p n B := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨by omega, by dsimp [B]; omega⟩, ?_⟩
      have sq : p^j * p^(2*s-j) = P^2 := by
        rw [← pow_add, show j+(2*s-j)=2*s by omega, Nat.mul_comm 2 s, pow_mul]
      have eq : n+n = (P+2*i)+p^j*p^(2*s-j) := by
        rw [sq]; dsimp [n]
        nlinarith only [congrArg (fun v : ℕ => P*v) hq]
      have low : P+2*i < p^j := by
        have hl : P*p ≤ p^j := by simpa [P, pow_succ] using Nat.pow_le_pow_right hp.pos hj1
        have hm := Nat.mul_le_mul_left P hp.two_le
        omega
      apply carry_of_odd_div (pow_pos hp.pos _)
      rw [eq, Nat.add_mul_div_left _ _ (pow_pos hp.pos _), Nat.div_eq_of_lt low, zero_add]
      exact ho.pow
    have bound := Finset.card_le_card sub
    rw [Nat.card_Ico, carries_card (le_max_right _ _)] at bound
    exact (padicValNat_dvd_iff_le (centralBinom_ne_zero n)).mpr (by omega)
  constructor
  · change i ≤ n ∧ P ∣ n-i ∧ p^s ∣ centralBinom n
    exact ⟨by dsimp [n]; omega, by simp [n], pass⟩
  · rintro m ⟨him,hd,hm⟩
    have hLow := (padicValNat_dvd_iff_le (centralBinom_ne_zero m)).mp hm
    have hUpper := carry_budget hp him ((Nat.modEq_iff_dvd' him).mpr hd)
    have hlog : Nat.log p (2*i) < 1 := Nat.log_lt_of_lt_pow' (by decide) (by simpa using hi)
    have hsmall := carries_card (p:=p) (n:=i) (B:=0) (by omega)
    simp [carries] at hsmall
    have hlogm : 2*s ≤ Nat.log p (2*m) := by omega
    have hmpos : 0 < m := by
      by_contra! hz
      have : m=0 := by omega
      simp [this] at hlogm
      omega
    have power : P^2 ≤ 2*m := by
      dsimp [P]; rw [← pow_mul, Nat.mul_comm s 2]
      exact Nat.pow_le_of_le_log (by omega) hlogm
    obtain ⟨t, ht⟩ := hd
    change m-i = P*t at ht
    have em : m=P*t+i := by omega
    have hqt : q ≤ t := by
      by_contra! h
      have hm' := Nat.mul_le_mul_left P (show 2*t+1 ≤ P by omega)
      rw [em] at power
      nlinarith only [power, hm', show 2*i < P by omega]
    change P*q+i ≤ m
    rw [em]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left P hqt) _

#print axioms least_center

end Erdos396PrimePowerSieve
