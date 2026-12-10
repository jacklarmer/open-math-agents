import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! Kummer's test at the first possible cofactor size for a repeated prime
power. The one-factor shell was treated in reduction R5.H3.R3. -/
namespace OMA.CarryShell
open Finset

/-- Below the next power, paying for e copies requires a carry at all of the
first e positions. This includes the case where the available digits are
too few to pay for the factor. -/
theorem full_carry_iff {p e x : ℕ} (hp : p.Prime) (cut : 2*x < p^(e+1)) :
    p^e ∣ x.centralBinom ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ e → p^j ≤ 2*(x%p^j) := by
  have loglt : Nat.log p (x+x) < e+1 :=
    Nat.log_lt_of_lt_pow' (by omega) (by simpa only [two_mul] using cut)
  have kum := Nat.factorization_choose' (p := p) (n := x) (k := x) hp loglt
  have total : (Ico 1 (e+1)).card = e := by rw [Nat.card_Ico]; omega
  rw [hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
    Nat.centralBinom_eq_two_mul_choose,two_mul,kum]
  conv_lhs => lhs; rw [←total]
  rw [(card_filter_le ..).ge_iff_eq,card_filter_eq_iff]
  simp only [mem_Ico, Nat.lt_succ_iff, two_mul, and_imp]

/-- For an odd prime the logarithmic obstruction is strict, so the endpoint
of the forbidden range is p^e(p^e+1). -/
theorem sharp_size {p e x : ℕ} (hp : p.Prime) (odd : Odd p) (hx : 0 < x)
    (copies : p^e ∣ x.centralBinom) :
    p^e*(p^e+1) ≤ 2*(p^e*x) := by
  have enough := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp copies
  rw [Nat.centralBinom_eq_two_mul_choose] at enough
  have limit := Nat.pow_factorization_choose_le (p := p) (k := x)
    (show 0 < 2*x by omega)
  have le := (Nat.pow_le_pow_right hp.pos enough).trans limit
  have strict : p^e < 2*x := by
    have oddPow := odd.pow (n := e)
    obtain ⟨k,hk⟩ := oddPow
    omega
  calc
    _ ≤ p^e*(2*x) := Nat.mul_le_mul_left _ strict
    _ = _ := by ring

/-- The lower endpoint is attained. Every positive j≤e sees the odd
residue 1 after doubling. A carry must have produced that residue. -/
theorem endpoint_attained {p e x : ℕ} (hp : p.Prime) (odd : Odd p) (endpoint : 2*x=p^e+1) :
    p^e ∣ x.centralBinom := by
  have p3 : 3 ≤ p := by
    obtain ⟨k,hk⟩ := odd
    have := hp.two_le
    omega
  have cut : 2*x < p^(e+1) := by
    rw [endpoint,pow_succ]
    have := pow_pos hp.pos e
    nlinarith [Nat.mul_le_mul_left (p^e) p3]
  apply (full_carry_iff hp cut).2
  intro j lo hi
  have larger : 1 < p^j := one_lt_pow' hp.one_lt (by omega)
  have d : p^j ∣ p^e := pow_dvd_pow p hi
  have residue : (2*x)%(p^j)=1 := by
    rw [endpoint,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,Nat.mod_eq_of_lt larger,
      zero_add,Nat.mod_eq_of_lt larger]
  by_contra! small
  have replace : (2*x)%(p^j)=(2*(x%(p^j)))%(p^j) := by
    simp
  rw [replace,Nat.mod_eq_of_lt small] at residue
  omega

end OMA.CarryShell

#print axioms OMA.CarryShell.full_carry_iff
#print axioms OMA.CarryShell.sharp_size
#print axioms OMA.CarryShell.endpoint_attained
