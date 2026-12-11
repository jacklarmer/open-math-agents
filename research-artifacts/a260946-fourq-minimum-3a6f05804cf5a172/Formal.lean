import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

namespace A260946

private theorem fourth_obstruction {p v : ℕ} (hp : p.Prime) (hv : 0 < v)
    (h : (v : ZMod p)^4 = 1) : p ∈ (v^4-1).primeFactors ∨ v = 1 := by
  by_cases one : v = 1
  · exact Or.inr one
  left
  have pos : 1 < v^4 := one_lt_pow₀ (by omega) (by decide)
  apply hp.mem_primeFactors _ (by omega)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub pos.le, Nat.cast_pow, Nat.cast_one, h, sub_self]

set_option maxRecDepth 100000 in
private theorem no_fourth {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (form : p = 4*q+1) (gt : 31 < p) :
    (60 : ZMod p)^4 ≠ 1 ∧ (480 : ZMod p)^4 ≠ 1 := by
  have small : q ≠ 9 ∧ q ≠ 15 ∧ q ≠ 69 ∧ q ≠ 3388 := by
    constructor
    · rintro rfl; norm_num at hq
    constructor
    · rintro rfl; norm_num at hq
    constructor <;> rintro rfl <;> norm_num at hq
  constructor
  · intro bad
    rcases fourth_obstruction (v := 60) hp (by decide) bad with mem | impossible
    · rw [show (60^4-1 : ℕ).primeFactors = {13,59,61,277} by decide +kernel] at mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      omega
    · omega
  · intro bad
    rcases fourth_obstruction (v := 480) hp (by decide) bad with mem | impossible
    · rw [show (480^4-1 : ℕ).primeFactors = {13,17,37,479,13553} by decide +kernel] at mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      omega
    · omega

/-- For prime `p = 4q + 1 > 31` with `q` prime, one of the products of the two
triangles `(3,4,5)` and `(6,8,10)` is a primitive root modulo `p`. -/
theorem fourq_two_products {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (form : p = 4*q+1) (gt : 31 < p) :
    IsPrimitiveRoot (60 : ZMod p) (p-1) ∨ IsPrimitiveRoot (480 : ZMod p) (p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  have qodd := hq.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := qodd
  have five : p % 8 = 5 := by omega
  have oddp : p % 2 = 1 := by omega
  have symbol : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (p := p) (by omega), ZMod.χ₈_nat_eq_if_mod_eight, five, oddp]
    decide
  have two : (2 : ZMod p)^(p/2) = -1 := by
    have h := legendreSym.eq_pow p 2
    rw [symbol] at h
    simpa using h.symm
  have minus : (-1 : ZMod p) ≠ 1 := by
    intro e
    have z : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -e
    have divides := (ZMod.natCast_eq_zero_iff 2 p).mp z
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) divides)
  have small_ne (n : ℕ) (hn : 0 < n) (hn' : n < p) : (n : ZMod p) ≠ 0 := by
    intro z
    exact hn'.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp z))
  have nz : (60 : ZMod p) ≠ 0 := by
    rw [show (60 : ZMod p) = 3*4*5 by ring]
    exact mul_ne_zero (mul_ne_zero (small_ne 3 (by decide) (by omega))
      (small_ne 4 (by decide) (by omega))) (small_ne 5 (by decide) (by omega))
  obtain ⟨four60, four480⟩ := no_fourth hp hq form gt
  have finish (v : ZMod p) (half : v^(p/2) = -1) (four : v^4 ≠ 1) :
      IsPrimitiveRoot v (p-1) := by
    have nzv : v ≠ 0 := by
      intro z
      rw [z, zero_pow (by omega : p/2 ≠ 0)] at half
      exact neg_ne_zero.mpr one_ne_zero half.symm
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one nzv)
    intro r hr divides
    rw [show p-1 = 4*q by omega] at divides
    rcases hr.dvd_mul.mp divides with hfour | hq'
    · have r2 : r = 2 := by
        have hh : r ∣ 2*2 := hfour
        rcases hr.dvd_mul.mp hh with h | h <;> exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
      subst r
      rw [show (p-1)/2 = p/2 by omega, half]
      exact minus
    · have rq := (Nat.prime_dvd_prime_iff_eq hr hq).mp hq'
      subst r
      rw [show p-1 = 4*q by omega, Nat.mul_div_cancel _ hq.pos]
      exact four
  rcases ZMod.pow_div_two_eq_neg_one_or_one p nz with one | neg
  · right
    apply finish _ _ four480
    rw [show (480 : ZMod p) = 60*2^3 by ring, mul_pow, pow_right_comm (2 : ZMod p), one, two]
    ring
  · exact Or.inl (finish _ neg four60)

/-- The original A260946 existence statement on the `4q+1` prime family,
with the additional hypotenuse bound `c ≤ 10`. -/
theorem fourq_triangle {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (form : p = 4*q+1) (gt : 31 < p) :
    ∃ a b c : ℕ, c ≤ 10 ∧ 0<a ∧ a<b ∧ c<p ∧ a^2+b^2=c^2 ∧
      IsPrimitiveRoot ((a*b*c : ℕ) : ZMod p) (p-1) := by
  rcases fourq_two_products hp hq form gt with h | h
  · exact ⟨3,4,5,by decide,by decide,by decide,by omega,by decide,by simpa using h⟩
  · exact ⟨6,8,10,by decide,by decide,by decide,by omega,by decide,by simpa using h⟩

end A260946

#print axioms A260946.fourq_two_products
#print axioms A260946.fourq_triangle
