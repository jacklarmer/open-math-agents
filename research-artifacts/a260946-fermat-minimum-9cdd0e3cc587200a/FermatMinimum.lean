import Classification

namespace A260946

/-- For primes in the indicated residue classes, each integer Pythagorean
triangle with hypotenuse below 15 has quadratic-residue product. -/
theorem hypotenuse_at_least_fifteen {p : ℕ} (hp : p.Prime) (gt : 31 < p)
    (mod4 : p%4=1) (mod5 : p%5=2) (mod8 : p%8=1) (mod3 : p%3=2)
    (mod13 : p%13=4 ∨ p%13=10) {c : ℕ} (mem : c ∈ primitiveHypotenuses p) :
    15 ≤ c := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have two : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two (p := p) (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
      show p%2=1 by omega, mod8]
    decide
  have reciprocity (r : ℕ) [Fact r.Prime] (hr : r ≠ 2) :
      legendreSym p r = legendreSym r ((p : ℤ) % r) := by
    rw [← legendreSym.quadratic_reciprocity_one_mod_four (q := r) mod4 hr]
    exact legendreSym.mod r p
  have three : legendreSym p 3 = -1 := by
    have e := reciprocity 3 (by decide)
    norm_num only [Nat.cast_ofNat] at e
    rw [e, show (p:ℤ)%3=2 by omega]
    norm_num
  have five : legendreSym p 5 = -1 := by
    have e := reciprocity 5 (by decide)
    norm_num only [Nat.cast_ofNat] at e
    rw [e, show (p:ℤ)%5=2 by omega]
    norm_num
  have thirteen : legendreSym p 13 = 1 := by
    have e := reciprocity 13 (by decide)
    norm_num only [Nat.cast_ofNat] at e
    rcases mod13 with h | h
    · rw [e, show (p:ℤ)%13=4 by omega]
      norm_num
    · rw [e, show (p:ℤ)%13=10 by omega]
      norm_num
  have s60 : legendreSym p 60 = 1 := by
    rw [show (60:ℤ)=2*2*3*5 by decide]
    simp only [legendreSym.mul, two, three, five]; decide
  have s480 : legendreSym p 480 = 1 := by
    rw [show (480:ℤ)=2*2*2*60 by decide]
    simp only [legendreSym.mul, two, s60]; decide
  have s780 : legendreSym p 780 = 1 := by
    rw [show (780:ℤ)=60*13 by decide]
    simp only [legendreSym.mul, s60, thirteen]; decide
  obtain ⟨a,b,ha,hab,_,eq,root⟩ := mem
  by_contra! small
  have bc : b < c := by nlinarith
  have table : ∀ x y z : Fin 15, 0<x.val → x.val<y.val →
      x.val^2 + y.val^2 = z.val^2 →
      x.val*y.val*z.val=60 ∨ x.val*y.val*z.val=480 ∨ x.val*y.val*z.val=780 := by
    decide +kernel
  have which := table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,small⟩ ha hab eq
  change a*b*c=60 ∨ a*b*c=480 ∨ a*b*c=780 at which
  have symbol : legendreSym p (a*b*c : ℕ) = 1 := by
    rcases which with e | e | e
    · simpa only [e, Nat.cast_ofNat] using s60
    · simpa only [e, Nat.cast_ofNat] using s480
    · simpa only [e, Nat.cast_ofNat] using s780
  have power := legendreSym.eq_pow p ((a*b*c : ℕ) : ℤ)
  rw [symbol] at power
  apply root.pow_ne_one_of_pos_of_lt (by omega : p/2 ≠ 0) (by omega)
  simpa using power.symm

end A260946

#print axioms A260946.hypotenuse_at_least_fifteen
