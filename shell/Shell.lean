import Mathlib

/-! Signed arc differences for adjoining an odd directed cycle around an interval of old labels. -/
namespace OddCycleShell

inductive Arc (d : ℕ) where
  | anchor
  | down (i : Fin d)
  | up (i : Fin d)

def difference (n d : ℕ) : Arc d → ℤ
  | .anchor => d
  | .down i => -((n : ℤ) + 2*d - 2*i.val)
  | .up i => (n : ℤ) + 2*d - 2*i.val - 1

def high (n d j : ℕ) : ℤ := (n : ℤ) + d + j

/-- The new cycle starts with the anchor from high 0 to high d, then runs between
the two intervals, descending the high labels and ascending the low labels. -/
theorem edge_formulas (n d : ℕ) (i : Fin d) :
    high n d d - high n d 0 = difference n d .anchor ∧
    (i.val : ℤ) - high n d (d-i.val) = difference n d (.down i) ∧
    high n d (d-(i.val+1)) - (i.val : ℤ) = difference n d (.up i) := by
  have := i.isLt
  simp only [high, difference]
  omega

/-- The anchor is the only possible collision with a crossing arc. -/
theorem injective_iff (n d : ℕ) :
    Function.Injective (difference n d) ↔ d ≤ n ∨ d%2 = n%2 := by
  constructor
  · intro h
    by_contra! hc
    let i : Fin d := ⟨(n+d-1)/2, by omega⟩
    have he : difference n d (.up i) = difference n d .anchor := by
      dsimp [difference, i]
      omega
    cases h he
  · intro hc x y he
    cases x <;> cases y <;> simp only [difference] at he
    all_goals first
      | rfl
      | apply congrArg Arc.down; apply Fin.ext; omega
      | apply congrArg Arc.up; apply Fin.ext; omega
      | exfalso; omega

def oriented (s : ℤ) (n d : ℕ) (x : Arc d) : ℤ := s * difference n d x

theorem oriented_injective {s : ℤ} (hs : s=1 ∨ s= -1) {n d : ℕ}
    (hc : d≤n ∨ d%2 = n%2) : Function.Injective (oriented s n d) := by
  intro x y he
  apply (injective_iff n d).2 hc
  rcases hs with rfl | rfl <;> simpa [oriented] using he

/-- The old arcs can have any distinct differences strictly between -n and n,
provided that they omit the signed anchor. -/
theorem extend_injective {α : Type*} {n d : ℕ} {s : ℤ}
    (hs : s=1 ∨ s= -1) (hc : d≤n ∨ d%2 = n%2) (old : α → ℤ)
    (hold : Function.Injective old) (hbound : ∀ x, |old x| < (n : ℤ))
    (hmiss : ∀ x, old x ≠ s * (d : ℤ)) :
    Function.Injective (Sum.elim old (oriented s n d)) := by
  have separate (x : α) (y : Arc d) : old x ≠ oriented s n d y := by
    intro he
    obtain ⟨hxlo, hxhi⟩ := abs_lt.mp (hbound x)
    cases y with
    | anchor => exact hmiss x he
    | down i =>
      have := i.isLt
      rcases hs with rfl | rfl <;> simp [oriented, difference] at he <;> omega
    | up i =>
      have := i.isLt
      rcases hs with rfl | rfl <;> simp [oriented, difference] at he <;> omega
  rintro (i|x) (j|y) he
  · exact congrArg Sum.inl (hold he)
  · exact (separate i y he).elim
  · exact (separate j x he.symm).elim
  · exact congrArg Sum.inr (oriented_injective hs hc he)

end OddCycleShell

#print axioms OddCycleShell.edge_formulas
#print axioms OddCycleShell.injective_iff
#print axioms OddCycleShell.extend_injective
