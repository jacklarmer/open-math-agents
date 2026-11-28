import Mathlib.Data.Nat.ModEq

/-! Centering an affine family of hole deficits. The argument uses
natural-number arithmetic and the fact that a step coprime to 2 is odd. -/

namespace ProgressionReflection

/-- An affine family of palindromic deficits exists exactly when its total
step span fits in the available width and the midpoint has integral offset. -/
theorem centering_iff {m s j : ℕ} :
    (∃ a : ℕ, 2*a+(m-1)*j+1 = s) ↔
      (m-1)*j < s ∧ (s-1) % 2 = ((m-1)*j) % 2 := by
  constructor
  · rintro ⟨a, ha⟩
    constructor <;> omega
  · rintro ⟨hspan,hpar⟩
    exact ⟨(s-1-(m-1)*j)/2, by omega⟩

/-- For the minimal allowed decrement j, k-j is odd. Under reflection parity
the necessary midpoint-integrality condition then follows automatically. -/
theorem center_offset_exists {m k N s j : ℕ} (hm : 0 < m)
    (hwidth : s+N=(m+1)*k) (hj : (j+1) % 2 = k % 2)
    (hpar : N % 2 = m % 2) (hspan : (m-1)*j<s) :
    ∃ a : ℕ, 2*a+(m-1)*j+1 = s := by
  apply centering_iff.mpr
  refine ⟨hspan, ?_⟩
  have hn := congrArg (· % 2) hwidth
  rw [Nat.mul_mod] at hn ⊢
  rcases Nat.mod_two_eq_zero_or_one m with he | ho
  · have hp : (m+1)%2 = 1 := by omega
    have hm' : (m-1)%2 = 1 := by omega
    simp only [hp, hm', one_mul, Nat.mod_mod] at hn ⊢
    omega
  · have hp : (m+1)%2 = 0 := by omega
    have hm' : (m-1)%2 = 0 := by omega
    simp only [hp, hm', zero_mul, Nat.zero_mod] at hn ⊢
    omega

/-- These deficits are in the required range and mirror about s-1. -/
theorem centered_deficits {m s j a : ℕ} (hm : 0 < m)
    (ha : 2*a+(m-1)*j+1 = s) (i : ℕ) (hi : i < m) :
    a+i*j < s ∧ (a+i*j)+(a+(m-1-i)*j)+1=s := by
  have ht : i+(m-1-i) = m-1 := by omega
  have hs := congrArg (· * j) ht
  simp only [Nat.add_mul] at hs
  omega

#print axioms center_offset_exists
#print axioms centered_deficits

end ProgressionReflection
