import Shell

/-! Absolute differences of the crossing arcs occupy one copy of a whole integer interval. -/
namespace OddCycleShell

def crossing {d : ℕ} : Fin d ⊕ Fin d → Arc d
  | .inl i => .down i
  | .inr i => .up i

def magnitude (n d : ℕ) : Fin d ⊕ Fin d → ℕ
  | .inl i => n + 2*(d-i.val)
  | .inr i => n + 2*(d-i.val) - 1

theorem crossing_abs {n d : ℕ} (x : Fin d ⊕ Fin d) :
    |difference n d (crossing x)| = (magnitude n d x : ℤ) := by
  cases x with
  | inl i =>
    have := i.isLt
    simp only [crossing, difference, magnitude, abs_neg]
    rw [abs_of_nonneg (by omega)]
    omega
  | inr i =>
    have := i.isLt
    simp only [crossing, difference, magnitude]
    rw [abs_of_nonneg (by omega)]
    omega

theorem magnitude_injective (n d : ℕ) : Function.Injective (magnitude n d) := by
  intro x y he
  cases x <;> cases y <;> simp only [magnitude] at he
  all_goals first
    | apply congrArg Sum.inl; apply Fin.ext; omega
    | apply congrArg Sum.inr; apply Fin.ext; omega
    | exfalso; omega

/-- Each integer strictly above n and at most n+2d occurs exactly once. -/
theorem crossing_band (n d k : ℕ) :
    (n < k ∧ k ≤ n+2*d) ↔ ∃! x, magnitude n d x = k := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hex : ∃ x, magnitude n d x = k := by
      by_cases hpar : (k-n)%2=0
      · let i : Fin d := ⟨d - (k-n)/2, by omega⟩
        exact ⟨.inl i, by dsimp [magnitude, i]; omega⟩
      · let i : Fin d := ⟨d - (k-n+1)/2, by omega⟩
        exact ⟨.inr i, by dsimp [magnitude, i]; omega⟩
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, hx, fun y hy => magnitude_injective n d (hy.trans hx.symm)⟩
  · rintro ⟨x, hx, _⟩
    cases x with
    | inl i => have := i.isLt; dsimp [magnitude] at hx; omega
    | inr i => have := i.isLt; dsimp [magnitude] at hx; omega

end OddCycleShell

#print axioms OddCycleShell.crossing_abs
#print axioms OddCycleShell.magnitude_injective
#print axioms OddCycleShell.crossing_band
