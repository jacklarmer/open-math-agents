import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

namespace A260946

private theorem fermat_power_residues (k : ℕ) :
    let x := 2^(2^(k+3))
    x%8=0 ∧ x%5=1 ∧ x%3=1 ∧ (x%13=3 ∨ x%13=9) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change _ at ih
    let x : ℕ := 2^(2^(k+3))
    change x%8=0 ∧ x%5=1 ∧ x%3=1 ∧ (x%13=3 ∨ x%13=9) at ih
    obtain ⟨h8,h5,h3,h13⟩ := ih
    have square : 2^(2^(k+1+3)) = x*x := by
      change 2^(2^((k+3)+1)) = 2^(2^(k+3)) * 2^(2^(k+3))
      rw [pow_succ (2:ℕ) (k+3), Nat.mul_two, pow_add]
    dsimp only
    rw [square]
    rcases h13 with l | l <;> simp [Nat.mul_mod x x, h8,h5,h3,l]

/-- Residues of every Fermat number greater than 31. Primality is not needed. -/
theorem fermat_residues {p m : ℕ} (form : p=2^(2^m)+1) (gt : 31<p) :
    p%4=1 ∧ p%5=2 ∧ p%8=1 ∧ p%3=2 ∧ (p%13=4 ∨ p%13=10) := by
  have large : 3≤m := by
    by_contra! bad
    interval_cases m <;> norm_num at form <;> omega
  obtain ⟨k,hk⟩ : ∃ k, m=k+3 := ⟨m-3,by omega⟩
  subst m
  obtain ⟨h8,h5,h3,h13⟩ := fermat_power_residues k
  omega

/-- The triangle `(9,12,15)` gives a primitive root at every Fermat prime
greater than 31. Its product is `18² · 5`. -/
theorem fermat_witness {p m : ℕ} (form : p=2^(2^m)+1) (hp : p.Prime) (gt : 31<p) :
    IsPrimitiveRoot (1620 : ZMod p) (p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨h4,h5,_,_,_⟩ := fermat_residues form gt
  have sym : legendreSym p 5 = -1 := by
    have r := legendreSym.quadratic_reciprocity_one_mod_four (q := 5) h4 (by decide)
    norm_num at r
    rw [← r, legendreSym.mod 5 p]
    norm_num only [Nat.cast_ofNat]
    rw [show (p:ℤ)%5=2 by omega]
    norm_num
  have five : (5:ZMod p)^(p/2) = -1 := by
    have h := legendreSym.eq_pow p 5
    rw [sym] at h
    simpa using h.symm
  have nz : (18:ZMod p) ≠ 0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 18 p).mp z
    exact (by omega : ¬p≤18) (Nat.le_of_dvd (by decide) d)
  have half : (1620:ZMod p)^(p/2) = -1 := by
    rw [show (1620:ZMod p) = 18^2*5 by ring, mul_pow, ← pow_mul,
      show 2*(p/2)=p-1 by omega, ZMod.pow_card_sub_one_eq_one nz, five, one_mul]
  have nzv : (1620:ZMod p) ≠ 0 := by
    intro z
    rw [z, zero_pow (by omega : p/2 ≠ 0)] at half
    exact neg_ne_zero.mpr one_ne_zero half.symm
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one nzv)
  intro r hr d
  rw [show p-1=2^(2^m) by omega] at d
  have r2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow d)
  subst r
  rw [show (p-1)/2=p/2 by omega, half]
  intro e
  have z : ((2:ℕ):ZMod p) = 0 := by push_cast; linear_combination -e
  have d := (ZMod.natCast_eq_zero_iff 2 p).mp z
  exact (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) d)

end A260946

#print axioms A260946.fermat_residues
#print axioms A260946.fermat_witness
