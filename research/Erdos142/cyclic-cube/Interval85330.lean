import IntervalBounds1610
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# A 53-point progression-free interval alphabet

Gavin Theobald's 53-point witness in [1,272] is recorded in J. Wróblewski's
database (https://www.math.uni.wroc.pl/~jwr/non-ave/DATABASE.TXT, entry
`a(53)<=272`). Subtracting one puts its elements in `Finset.range 272`.
-/

namespace HighDigit53

private def points : List ℕ := [0, 4, 6, 9, 10, 13, 15, 23, 25, 28, 29, 32, 34, 61, 63, 66, 67, 70, 72, 80, 82, 85, 86, 89, 91, 95, 114, 152, 171, 185, 187, 188, 192, 193, 195, 204, 206, 207, 211, 212, 214, 242, 244, 245, 249, 250, 252, 261, 263, 264, 268, 269, 271]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem pair_check :
    ∀ a ∈ points, ∀ b ∈ points, a = b ∨ b+b < a ∨ b+b-a ∉ points := by
  decide +kernel

private theorem free : ThreeAPFree (points.toFinset : Set ℕ) := by
  intro a ha b hb c hc eq
  have ha' : a ∈ points := List.mem_toFinset.mp ha
  have hb' : b ∈ points := List.mem_toFinset.mp hb
  have hc' : c ∈ points := List.mem_toFinset.mp hc
  rcases pair_check a ha' b hb' with h | h | h
  · exact h
  · omega
  · exact (h ((by omega : c = b+b-a) ▸ hc')).elim

theorem roth_bound : 53 ≤ rothNumberNat 272 := by
  exact ThreeAPFree.le_rothNumberNat points.toFinset free
    (by decide +kernel) (by decide +kernel)

end HighDigit53

namespace DigitalProduct

/-- Combine the 1,610-point cyclic alphabet with Theobald's ordinary 53-point
alphabet at the most significant digit. The bound holds at every depth. -/
theorem explicit_53_high (t : ℕ) {k N : ℕ} (hk : 3 ≤ k) (hN : 75625^t * 272 ≤ N) :
    1610^t * 53 ≤ Set.IsAPOfLengthFree.maxCard k N := by
  exact (Nat.mul_le_mul_left _ HighDigit53.roth_bound).trans (explicit_with_high 272 t hk hN)

/-- The 85,330-point instance in the ordinary interval starting at one. -/
theorem finite_interval_85330 {k N : ℕ} (hk : 3 ≤ k) (hN : 20570000 ≤ N) :
    85330 ≤ Set.IsAPOfLengthFree.maxCard k N :=
  explicit_53_high 1 hk hN

end DigitalProduct
