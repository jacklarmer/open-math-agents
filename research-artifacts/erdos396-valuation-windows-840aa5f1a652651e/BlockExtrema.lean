import CarryShell
import BlockValuation

namespace OMA.CarryShell

/-- No input with at most `m` base-`p` digits generates more than `m` carries. -/
theorem block_carry_upper {p m r : ℕ} (hp : p.Prime) (hr : r < p^m) :
    r.centralBinom.factorization p ≤ m := by
  have bound : 2*r < p^(m+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^m) hp.two_le
    omega
  have hlog := Nat.log_lt_of_lt_pow' (by omega : m+1 ≠ 0) bound
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.factorization_choose_le_log.trans (by omega)

/-- The last residue of a full block attains the largest possible carry count. -/
theorem block_last_carries {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p^m - 1).centralBinom.factorization p = m := by
  have pos := pow_pos hp.pos m
  have less : p^m-1 < p^m := by omega
  apply le_antisymm (block_carry_upper hp less)
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp
  apply (full_carry_iff hp (show 2*(p^m-1) < p^(m+1) by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^m) hp.two_le
    omega)).mpr
  intro j hj hjm
  have large : 1 < p^j := one_lt_pow' hp.one_lt (by omega)
  have d : p^j ∣ p^m := pow_dvd_pow p hjm
  have eqmod : (p^m-1+1) % p^j = 0 := by
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_zero_of_dvd d]
  rw [Nat.add_mod, Nat.mod_eq_of_lt large] at eqmod
  have lt := Nat.mod_lt (p^m-1) (by omega : 0 < p^j)
  by_contra! small
  rw [Nat.mod_eq_of_lt (by omega)] at eqmod
  omega

section Prefix

variable {p m a : ℕ} (hp : p.Prime)
include hp

theorem block_all_iff (e : ℕ) :
    (∀ r < p^m, p^e ∣ (a*p^m+r).centralBinom) ↔ p^e ∣ a.centralBinom := by
  have pos := pow_pos hp.pos m
  constructor
  · intro h
    have base := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp (h 0 pos)
    rw [centralBinom_factorization_block hp pos] at base
    apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr
    simpa [Nat.not_le.mpr pos] using base
  · intro h r hr
    have base := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp h
    rw [hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),centralBinom_factorization_block hp hr]
    omega

theorem block_some_iff (hm : 0 < m) (e : ℕ) :
    (∃ r < p^m, p^e ∣ (a*p^m+r).centralBinom) ↔
    e ≤ a.centralBinom.factorization p + m + (2*a+1).factorization p := by
  have one : 1 < p^m := one_lt_pow' hp.one_lt hm.ne'
  constructor
  · rintro ⟨r,hr,h⟩
    have v := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp h
    rw [centralBinom_factorization_block hp hr] at v
    have bound := block_carry_upper hp hr
    split at v <;> omega
  · intro h
    refine ⟨p^m-1,by omega,?_⟩
    rw [hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),centralBinom_factorization_block hp (by omega),
      block_last_carries hp, if_pos (by omega)]
    exact h

end Prefix

/-- For an odd prime, the earliest block on which every cofactor pays `e` copies
starts at prefix `(p^e+1)/2`, independent of the chosen block width. -/
theorem first_full_block {p e m x : ℕ} (hp : p.Prime) (odd : Odd p)
    (he : 0 < e) (hx : 2*x = p^e+1) :
    (∀ r < p^m, p^e ∣ (x*p^m+r).centralBinom) ∧
    ∀ a < x, ∃ r < p^m, ¬p^e ∣ (a*p^m+r).centralBinom := by
  refine ⟨(block_all_iff hp e).mpr (endpoint_attained hp odd hx), ?_⟩
  intro a ha
  by_contra! h
  have div := (block_all_iff hp e).mp h
  by_cases ha0 : a = 0
  · subst a
    simp [hp.ne_one, he.ne'] at div
  · have size := sharp_size hp odd (Nat.pos_of_ne_zero ha0) div
    have pos := pow_pos hp.pos e
    have lower : p^e+1 ≤ 2*a := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_left_comm] using size) pos
    omega

end OMA.CarryShell

#print axioms OMA.CarryShell.block_last_carries
#print axioms OMA.CarryShell.block_all_iff
#print axioms OMA.CarryShell.block_some_iff
#print axioms OMA.CarryShell.first_full_block
