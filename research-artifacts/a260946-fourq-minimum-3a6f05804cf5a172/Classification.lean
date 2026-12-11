import Formal

namespace A260946

private theorem nonzero_prime_mod {n d : ℕ} (hn : n.Prime) (hd : 1 < d) (lt : d < n) :
    n % d ≠ 0 := by
  intro z
  have := hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero z)
  omega

private theorem legendre_choices {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (form : p = 4*q+1) (gt : 31 < p) :
    (p%5 = 4 → legendreSym p 480 = 1) ∧ (p%5 ≠ 4 → legendreSym p 60 = 1) := by
  have hp : p.Prime := Fact.out
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have p3 := nonzero_prime_mod hp (by decide : 1 < 3) (by omega)
  have q3 := nonzero_prime_mod hq (by decide : 1 < 3) (by omega)
  have p5 := nonzero_prime_mod hp (by decide : 1 < 5) (by omega)
  have q5 := nonzero_prime_mod hq (by decide : 1 < 5) (by omega)
  have qr := hq.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := qr
  have rem3 : p % 3 = 2 := by omega
  have rem5 : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  have mod4 : p%4 = 1 := by omega
  have two : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (p := p) (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
      show p%2=1 by omega, show p%8=5 by omega]
    decide
  have three : legendreSym p 3 = -1 := by
    have r := legendreSym.quadratic_reciprocity_one_mod_four (q := 3) mod4 (by decide)
    norm_num only [Nat.cast_ofNat] at r
    have ir : (p : ℤ)%3 = 2 := by omega
    rw [← r, legendreSym.mod 3 p]
    norm_num [ir]
  have five : legendreSym p 5 = legendreSym 5 ((p : ℤ) % 5) := by
    have r := legendreSym.quadratic_reciprocity_one_mod_four (q := 5) mod4 (by decide)
    norm_num only [Nat.cast_ofNat] at r
    rw [← r]
    exact legendreSym.mod 5 p
  have s60 : legendreSym p 60 = -legendreSym p 5 := by
    rw [show (60:ℤ)=2*2*3*5 by decide]
    simp only [legendreSym.mul, two, three]
    ring
  have s480 : legendreSym p 480 = -legendreSym p 60 := by
    rw [show (480:ℤ) = 2*2*2*60 by decide]
    simp only [legendreSym.mul, two]
    ring
  constructor
  · intro h
    rw [s480, s60, five, show (p:ℤ)%5=4 by omega]
    norm_num
  · intro h
    rcases rem5 with m | m | m
    · rw [s60, five, show (p:ℤ)%5=2 by omega]
      norm_num
    · rw [s60, five, show (p:ℤ)%5=3 by omega]
      norm_num
    · contradiction

private theorem symbol_one_excludes {p : ℕ} [Fact p.Prime] (gt : 31<p)
    (x : ℕ) (hx : legendreSym p x = 1) : ¬ IsPrimitiveRoot (x : ZMod p) (p-1) := by
  intro h
  have half := legendreSym.eq_pow p (x:ℤ)
  rw [hx] at half
  have e : (x : ZMod p)^(p/2) = 1 := by simpa using half.symm
  have d := (h.pow_eq_one_iff_dvd _).mp e
  have := Nat.le_of_dvd (by omega : 0<p/2) d
  omega

/-- Precisely one of the two integer products gives a primitive root. -/
theorem fourq_root_classification {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (form : p=4*q+1) (gt : 31<p) :
    (IsPrimitiveRoot (60 : ZMod p) (p-1) ↔ p%5=4) ∧
    (IsPrimitiveRoot (480 : ZMod p) (p-1) ↔ p%5≠4) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s480,s60⟩ := legendre_choices hq form gt
  have either := fourq_two_products hp hq form gt
  by_cases m : p%5=4
  · have hn := symbol_one_excludes gt 480 (s480 m)
    have h := either.resolve_right hn
    exact ⟨⟨fun _ => m,fun _ => h⟩,⟨fun x => (hn x).elim,fun a => (a m).elim⟩⟩
  · have hn := symbol_one_excludes gt 60 (s60 m)
    have h := either.resolve_left hn
    exact ⟨⟨fun x => (hn x).elim,fun a => (m a).elim⟩,⟨fun _ => m,fun _ => h⟩⟩

/-- Hypotenuses of the triangles in the defining existence test for OEIS A260946. -/
def primitiveHypotenuses (p : ℕ) : Set ℕ :=
  {c | ∃ a b : ℕ, 0<a ∧ a<b ∧ c<p ∧ a^2+b^2=c^2 ∧
    IsPrimitiveRoot ((a*b*c : ℕ) : ZMod p) (p-1)}

private theorem only_small_triangle {a b c : ℕ} (ha : 0<a) (ab : a<b)
    (hc : c<10) (eq : a^2+b^2=c^2) : a=3 ∧ b=4 ∧ c=5 := by
  have bc : b<c := by nlinarith
  let x : Fin 10 := ⟨a,by omega⟩
  let y : Fin 10 := ⟨b,by omega⟩
  let z : Fin 10 := ⟨c,hc⟩
  have tab : ∀ x y z : Fin 10, 0<x.val → x.val<y.val →
      x.val^2 + y.val^2 = z.val^2 → x.val=3 ∧ y.val=4 ∧ z.val=5 := by decide +kernel
  exact tab x y z ha ab eq

/-- The least admissible hypotenuse is 5 in the residue class 4 modulo 5
and 10 in the other residue classes for primes of the form `4q+1`. -/
theorem fourq_least_hypotenuse {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (form : p=4*q+1) (gt : 31<p) :
    IsLeast (primitiveHypotenuses p) (if p%5=4 then 5 else 10) := by
  obtain ⟨r60,r480⟩ := fourq_root_classification hp hq form gt
  split_ifs with m
  · constructor
    · exact ⟨3,4,by decide,by decide,by omega,by decide,by simpa using r60.mpr m⟩
    · rintro c ⟨a,b,ha,ab,_,eq,_⟩
      by_contra! small
      obtain ⟨_,_,h⟩ := only_small_triangle ha ab (by omega : c<10) eq
      omega
  · constructor
    · exact ⟨6,8,by decide,by decide,by omega,by decide,by simpa using r480.mpr m⟩
    · rintro c ⟨a,b,ha,ab,_,eq,root⟩
      by_contra! small
      obtain ⟨rfl,rfl,rfl⟩ := only_small_triangle ha ab small eq
      exact m (r60.mp (by simpa using root))

end A260946

#print axioms A260946.fourq_root_classification
#print axioms A260946.fourq_least_hypotenuse
