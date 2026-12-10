import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace OMA.CarryShell

private theorem factorial_peel {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n.factorial = padicValNat p (n / p).factorial + n / p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← padicValNat_mul_div_factorial (p := p) n]
  exact padicValNat_factorial_mul (n / p)

/-- Separate an arbitrary complete prefix from a lower block of `m` digits. -/
theorem factorial_valuation_block {p : ℕ} (hp : p.Prime) (m a r : ℕ) (hr : r < p^m) :
    padicValNat p (a*p^m+r).factorial = padicValNat p a.factorial +
      a * padicValNat p (p^m).factorial + padicValNat p r.factorial := by
  induction m generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r
    simp
  | succ m ih =>
    have hq : r / p < p^m := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using hr)
    have div : (a*p^(m+1)+r)/p = a*p^m+r/p := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (a * p^m) p, Nat.mul_add_div hp.pos]
    have divpow : p^(m+1)/p = p^m := by simp [pow_succ, hp.pos]
    have vpow := factorial_peel hp (p^(m+1))
    rw [divpow] at vpow
    rw [factorial_peel hp (a*p^(m+1)+r), div, ih _ hq, vpow, factorial_peel hp r]
    ring

private theorem central_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n.centralBinom + 2 * padicValNat p n.factorial =
      padicValNat p (2*n).factorial := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := congrArg (padicValNat p) (Nat.add_choose_mul_factorial_mul_factorial n n)
  rw [show n+n = 2*n by omega, ← Nat.centralBinom_eq_two_mul_choose,
      padicValNat.mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero n) n.factorial_ne_zero) n.factorial_ne_zero,
      padicValNat.mul (Nat.centralBinom_ne_zero n) n.factorial_ne_zero] at h
  omega

/-- The extra valuation from a carry out of the low block is exactly the
valuation of the next odd number `2*a+1`. -/
theorem centralBinom_padicValNat_block {p m a r : ℕ} (hp : p.Prime) (hr : r < p^m) :
    padicValNat p (a*p^m+r).centralBinom = padicValNat p a.centralBinom +
      padicValNat p r.centralBinom + (if p^m ≤ 2*r then padicValNat p (2*a+1) else 0) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have vx := central_factorial hp (a*p^m+r)
  have va := central_factorial hp a
  have vr := central_factorial hp r
  rw [factorial_valuation_block hp m a r hr] at vx
  split_ifs with carry
  · let s := 2*r-p^m
    have hs : s < p^m := by dsimp [s]; omega
    have low : 2*r = 1*p^m+s := by dsimp [s]; omega
    have full : 2*(a*p^m+r) = (2*a+1)*p^m+s := by rw [mul_add, ← mul_assoc, low]; ring
    rw [full, factorial_valuation_block hp m (2*a+1) s hs] at vx
    rw [low, factorial_valuation_block hp m 1 s hs] at vr
    simp only [Nat.factorial_one, padicValNat_one_right, zero_add, one_mul] at vr
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)] at vx
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at vx
    omega
  · have low : 2*r < p^m := by omega
    rw [show 2*(a*p^m+r) = (2*a)*p^m+2*r by ring,
      factorial_valuation_block hp m (2*a) (2*r) low, Nat.mul_assoc] at vx
    omega

theorem centralBinom_factorization_block {p m a r : ℕ} (hp : p.Prime) (hr : r < p^m) :
    (a*p^m+r).centralBinom.factorization p = a.centralBinom.factorization p +
      r.centralBinom.factorization p + (if p^m ≤ 2*r then (2*a+1).factorization p else 0) := by
  simpa only [Nat.factorization_def _ hp] using (centralBinom_padicValNat_block (a := a) hp hr)

end OMA.CarryShell

#print axioms OMA.CarryShell.factorial_valuation_block
#print axioms OMA.CarryShell.centralBinom_factorization_block
