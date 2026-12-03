import AxisEndpoint
import ExcludeMid

namespace Mod330

/-- The global opposite-parity gcd normalization can always be realized at
three. The projected mod-110 certificate rules out the sole smaller alternative
left by the structural bound. -/
theorem exists_bad_three {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
        (3 : V) ∈ B ∧ CrossGcdMin B 3 := by
  obtain ⟨B,hB,heven,g,hg,hgB,hmin⟩ := exists_normalized_bad_global_min hA
  have small := global_cross_gcd_lt_eleven hB heven hmin
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  have cases : g = 3 ∨ g = 5 := by omega
  rcases cases with rfl | rfl
  · exact ⟨B,hB,heven,hgB,hmin⟩
  · exact (exclude_global_five hB heven hgB hmin).elim

theorem registered_of_normalized_three
    (exclude : ∀ B : Finset V, Bad B → (B.filter fun x => x.val % 2 = 0).card ≤ 4 →
      (3 : V) ∈ B → CrossGcdMin B 3 → False) :
    ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) → CapacityViolation A := by
  intro A hcard hzero hgen hunit
  by_contra hn
  obtain ⟨B,hB,he,h3,hm⟩ := exists_bad_three
    (A := A) ⟨hcard,hzero,hgen,hunit,fun col => hn (collision_violation col)⟩
  exact exclude B hB he h3 hm

#print axioms exists_bad_three
#print axioms registered_of_normalized_three
end Mod330
