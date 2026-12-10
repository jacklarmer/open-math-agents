import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

namespace OMA.CarryShell.DigitBlock

/-- Appending a block of exactly m digits does not change the sum of its two pieces. -/
theorem sum_digits_block {p m r : ℕ} (hp : 1 < p) (hr : r < p ^ m) (a : ℕ) :
    (p.digits (a * p^m + r)).sum = (p.digits a).sum + (p.digits r).sum := by
  obtain rfl | ha := Nat.eq_zero_or_pos a
  · simp
  have len := (Nat.digits_length_le_iff hp r).mpr hr
  have h := Nat.digits_append_zeroes_append_digits (b := p) (n := r) (m := a)
    (k := m - (p.digits r).length) hp ha
  rw [Nat.add_sub_of_le len] at h
  rw [Nat.add_comm, Nat.mul_comm a, ← h]
  simp [add_comm]

private theorem factorial_balance {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (p-1) * padicValNat p n.factorial + (p.digits n).sum = n := by
  rw [sub_one_mul_padicValNat_factorial, Nat.sub_add_cancel (Nat.digit_sum_le p n)]

/-- Incrementing an integer removes one p-1 from its digit sum per trailing p-1 digit. -/
theorem sum_digits_succ {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (p.digits (n+1)).sum + (p-1) * padicValNat p (n+1) = (p.digits n).sum + 1 := by
  have small := factorial_balance (p := p) n
  have big := factorial_balance (p := p) (n+1)
  rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Nat.mul_add] at big
  rw [Nat.succ_eq_add_one] at big
  omega

private theorem central_balance {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (p-1) * padicValNat p n.centralBinom + (p.digits (2*n)).sum = 2 * (p.digits n).sum := by
  have f : n.centralBinom * n.factorial * n.factorial = (2*n).factorial := by
    simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  have vals := congrArg (padicValNat p) f
  rw [padicValNat.mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n))
      (Nat.factorial_ne_zero n), padicValNat.mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n)] at vals
  have small := factorial_balance (p := p) n
  have big := factorial_balance (p := p) (2*n)
  rw [← vals, Nat.mul_add, Nat.mul_add] at big
  omega

/-- A carry out of the low block contributes exactly the valuation of 2a+1. -/
theorem central_valuation_block {p m r : ℕ} (hp : p.Prime) (hr : r < p^m) (a : ℕ) :
    padicValNat p (a*p^m+r).centralBinom =
      padicValNat p a.centralBinom + padicValNat p r.centralBinom +
        if p^m ≤ 2*r then padicValNat p (2*a+1) else 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha := central_balance (p := p) a
  have hlow := central_balance (p := p) r
  have hfull := central_balance (p := p) (a*p^m+r)
  rw [sum_digits_block hp.one_lt hr] at hfull
  apply Nat.mul_left_cancel (show 0 < p-1 by have := hp.one_lt; omega)
  by_cases hc : p^m ≤ 2*r
  · let d := 2*r-p^m
    have hd : d < p^m := by dsimp [d]; omega
    have cut : 2*r = 1*p^m+d := by dsimp [d]; omega
    have split : 2*(a*p^m+r) = (2*a+1)*p^m+d := by
      calc 2*(a*p^m+r) = 2*a*p^m+2*r := by ring
           _ = (2*a+1)*p^m+d := by rw [cut]; ring
    rw [cut, sum_digits_block hp.one_lt hd 1, Nat.digits_of_lt p 1 (by decide) hp.one_lt] at hlow
    simp only [List.sum_cons, List.sum_nil, add_zero] at hlow
    rw [split, sum_digits_block hp.one_lt hd] at hfull
    have hs := sum_digits_succ (p := p) (2*a)
    rw [if_pos hc, Nat.mul_add, Nat.mul_add]
    omega
  · have split : 2*(a*p^m+r) = (2*a)*p^m+2*r := by ring
    rw [split, sum_digits_block hp.one_lt (Nat.lt_of_not_ge hc)] at hfull
    rw [if_neg hc, Nat.add_zero, Nat.mul_add]
    omega

end OMA.CarryShell.DigitBlock

#print axioms OMA.CarryShell.DigitBlock.sum_digits_block
#print axioms OMA.CarryShell.DigitBlock.sum_digits_succ
#print axioms OMA.CarryShell.DigitBlock.central_valuation_block
