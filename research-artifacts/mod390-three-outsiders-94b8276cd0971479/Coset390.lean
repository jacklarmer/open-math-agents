import Mod130Common

namespace Mod390

abbrev V := ZMod 390

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a, S ≠ T ∧ centeredSum a S = centeredSum a T

/-- Identifies the quotient coordinates with the multiples of 3. -/
def triple : Mod130.V →+ V where
  toFun x := ((3*x.val : ℕ) : V)
  map_zero' := by simp
  map_add' x y := by
    change ((3*(x+y).val : ℕ) : V) = ((3*x.val : ℕ) : V) + ((3*y.val : ℕ) : V)
    rw [← Nat.cast_add, ← Nat.mul_add, ZMod.val_add]
    apply ZMod.val_injective 390
    have mod3 (n : ℕ) : (3*n)%390 = 3*(n%130) := Nat.mul_mod_mul_left 3 n 130
    simp only [ZMod.val_natCast, mod3, Nat.mod_mod]

private theorem triple_val (x : Mod130.V) : (triple x).val = 3*x.val := by
  change (((3*x.val : ℕ) : V)).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := x.val_lt; omega)]

def coset (c : Fin 3) : Mod130.V ↪ V where
  toFun x := triple x + (c.val : V)
  inj' := by
    intro x y h
    have eq := congrArg ZMod.val (add_right_cancel h)
    rw [triple_val, triple_val] at eq
    apply ZMod.val_injective 130
    omega

theorem coset_val (c : Fin 3) (x : Mod130.V) : ((coset c) x).val = 3*x.val+c.val := by
  change (triple x+(c.val : V)).val = _
  rw [ZMod.val_add, triple_val, ZMod.val_natCast, Nat.mod_eq_of_lt (show c.val < 390 by omega),
    Nat.mod_eq_of_lt (by have := x.val_lt; omega)]

theorem coset_range (c : Fin 3) (y : V) : (∃ x, coset c x = y) ↔ y.val%3 = c.val := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [coset_val]
    omega
  · intro hy
    refine ⟨((y.val/3 : ℕ) : Mod130.V), ZMod.val_injective 390 ?_⟩
    rw [coset_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := y.val_lt; omega)]
    omega

theorem centered_coset (c : Fin 3) (a : Mod130.V) (S : Finset Mod130.V) :
    centeredSum (coset c a) (S.map (coset c)) = triple (Mod130.centeredSum a S) := by
  simp only [centeredSum, Mod130.centeredSum, Finset.sum_map, map_sum, map_sub]
  apply Finset.sum_congr rfl
  intro x _
  change (triple x + c.val) - (triple a + c.val) = triple x - triple a
  abel

/-- A seven-point collision theorem in Z/130 bounds every residue class mod 3 in Z/390. -/
theorem class_le_six_of_seven
    (seven : ∀ B : Finset Mod130.V, B.card = 7 → Mod130.Collision B)
    (A : Finset V) (hA : ¬ Collision A) (c : Fin 3) :
    (A.filter fun y => y.val%3 = c.val).card ≤ 6 := by
  classical
  let P := Finset.univ.filter fun x : Mod130.V => coset c x ∈ A
  have memP (x : Mod130.V) : x ∈ P ↔ coset c x ∈ A := by simp [P]
  have eq : P.map (coset c) = A.filter fun y => y.val%3 = c.val := by
    ext y
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(memP x).mp hx, (coset_range c _).mp ⟨x,rfl⟩⟩
    · rintro ⟨hy,hc⟩
      obtain ⟨x,rfl⟩ := (coset_range c _).mpr hc
      exact ⟨x,(memP x).mpr hy,rfl⟩
  rw [← eq, Finset.card_map]
  by_contra! hlarge
  obtain ⟨B, hBP, hB⟩ := Finset.exists_subset_card_eq (show 7 ≤ P.card by omega)
  obtain ⟨a, ha, S, hS, T, hT, hne, hv⟩ := seven B hB
  have sub (U : Finset Mod130.V) (hU : U ⊆ B.erase a) :
      U.map (coset c) ⊆ A.erase (coset c a) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hn,hxB⟩ := Finset.mem_erase.mp (hU hx)
    exact Finset.mem_erase.mpr ⟨fun e => hn ((coset c).injective e), (memP x).mp (hBP hxB)⟩
  apply hA
  exact ⟨coset c a,(memP a).mp (hBP ha), S.map (coset c), sub S hS, T.map (coset c), sub T hT,
    fun he => hne ((Finset.map_injective (coset c)) he), by simpa only [centered_coset] using congrArg triple hv⟩

/-- The collision in a class containing seven elements supplies the divisor 390
witness in the registered capacity proposition for this modulus. -/
theorem violation_of_heavy_class
    (seven : ∀ B : Finset Mod130.V, B.card = 7 → Mod130.Collision B)
    (A : Finset V) (c : Fin 3) (heavy : 7 ≤ (A.filter fun y => y.val%3 = c.val).card) :
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 390 ∧ ∃ r < d,
      390/d < ((A.erase a).powerset.filter (fun S => (centeredSum a S).val%d = r)).card := by
  classical
  have col : Collision A := by
    by_contra hn
    have cap := class_le_six_of_seven seven A hn c
    omega
  obtain ⟨a,ha,S,hS,T,hT,unequal,same⟩ := col
  refine ⟨a, ha, 390, by decide, by decide, (centeredSum a S).val, (centeredSum a S).val_lt, ?_⟩
  change 1 < _
  apply Finset.one_lt_card.mpr
  refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, Nat.mod_eq_of_lt (centeredSum a S).val_lt⟩,
    T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, ?_⟩, unequal⟩
  rw [← same, Nat.mod_eq_of_lt (centeredSum a S).val_lt]

end Mod390

#print axioms Mod390.class_le_six_of_seven
#print axioms Mod390.violation_of_heavy_class
