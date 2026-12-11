import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! At the prime used to test the auxiliary counting estimate, the original
Pythagorean primitive-root condition has the explicit witness (6, 8, 10). -/

namespace A260946

set_option maxRecDepth 50000 in
theorem parent_witness_12437 :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ c < 12437 ∧ a^2 + b^2 = c^2 ∧
      IsPrimitiveRoot ((a*b*c : ℕ) : ZMod 12437) (12437-1) := by
  refine ⟨6,8,10,by decide,by decide,by decide,by decide,?_⟩
  change IsPrimitiveRoot (480 : ZMod 12437) 12436
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
  intro p prime divides
  have mem : p ∈ (12436 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨prime,divides,by decide⟩
  rw [show (12436 : ℕ).primeFactors = {2,3109} by decide +kernel] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl <;> decide +kernel

end A260946

#print axioms A260946.parent_witness_12437
