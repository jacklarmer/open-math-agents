import Mathlib

/-! A signed-difference permutation on an interval, obtained by replacing
the fixed point of an affine permutation with a four-cycle. -/
namespace AffineCircuit

def oldNext (t x : ℤ) : ℤ :=
  if 2*x+2 ≤ 9*t+2 then 9*t-2*x else 18*t+2-2*x

def successor (t x : ℤ) : ℤ :=
  if x = 3*t then 9*t+4
  else if x = 9*t+4 then 9*t+2
  else if x = 9*t+2 then 9*t+3
  else if x = 9*t+3 then 3*t
  else oldNext t x

theorem old_mod (t x : ℤ) : oldNext t x ≡ -2*x-2 [ZMOD 9*t+2] := by
  rw [Int.modEq_iff_dvd]
  unfold oldNext
  split_ifs
  · use -1; ring
  · use -2; ring

theorem successor_bounds {t x : ℤ} (ht : 0 < t) (hx : 0 ≤ x ∧ x < 9*t+5) :
    0 ≤ successor t x ∧ successor t x < 9*t+5 := by
  unfold successor oldNext
  split_ifs <;> omega

theorem successor_injective {t x y : ℤ} (odd : t % 2 = 1)
    (hx : 0 ≤ x ∧ x < 9*t+5) (hy : 0 ≤ y ∧ y < 9*t+5)
    (same : successor t x = successor t y) : x = y := by
  unfold successor oldNext at same
  split_ifs at same <;> omega

theorem differences_injective {t x y : ℤ}
    (hx : 0 ≤ x ∧ x < 9*t+5) (hy : 0 ≤ y ∧ y < 9*t+5)
    (same : successor t x - x = successor t y - y) : x = y := by
  unfold successor oldNext at same
  split_ifs at same <;> omega

def vertexMap (k : ℕ) (x : Fin (18*k+14)) : Fin (18*k+14) :=
  let t : ℤ := 2*(k:ℤ)+1
  let y := successor t x.val
  have bounds := successor_bounds (t:=t) (x:=x.val) (by dsimp [t]; omega)
    (by dsimp [t]; have := x.isLt; omega)
  ⟨y.toNat, by dsimp [y,t] at *; omega⟩

theorem vertexMap_cast (k : ℕ) (x : Fin (18*k+14)) :
    ((vertexMap k x).val : ℤ) = successor (2*(k:ℤ)+1) x.val := by
  unfold vertexMap
  apply Int.toNat_of_nonneg
  apply (successor_bounds (by omega) (by have := x.isLt; omega)).1

noncomputable def permutation (k : ℕ) : Equiv.Perm (Fin (18*k+14)) :=
  Equiv.ofBijective (vertexMap k) (Finite.injective_iff_bijective.mp (by
    intro x y same
    have h := congrArg (fun z : Fin (18*k+14) => (z.val : ℤ)) same
    simp only [vertexMap_cast] at h
    have a := x.isLt
    have b := y.isLt
    apply Fin.ext
    have := successor_injective (t:=2*(k:ℤ)+1) (by omega) (by omega) (by omega) h
    omega))

theorem graceful (k : ℕ) : Function.Injective (fun x : Fin (18*k+14) =>
    (((permutation k x).val : ℤ) - (x.val : ℤ))) := by
  intro x y h
  change ((vertexMap k x).val : ℤ) - x.val = ((vertexMap k y).val : ℤ) - y.val at h
  simp only [vertexMap_cast] at h
  have a := x.isLt
  have b := y.isLt
  apply Fin.ext
  have := differences_injective (t:=2*(k:ℤ)+1) (by omega) (by omega) h
  omega

#print axioms old_mod
#print axioms successor_bounds
#print axioms successor_injective
#print axioms differences_injective
#print axioms graceful
end AffineCircuit
