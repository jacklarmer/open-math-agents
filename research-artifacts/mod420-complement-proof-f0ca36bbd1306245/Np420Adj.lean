import Np420CheckDiff
import Np420Check

namespace Mod420.Check

theorem adj_hit {x y : V} (h : (y-x).val.gcd 140 ≠ 1) :
    (adj x.val).testBit y.val = true := by
  have mask : ∀ z : Fin 420, z.val.gcd 140 ≠ 1 → compat.testBit z.val = true := by decide +kernel
  have small : compat < 2^420 := by decide +kernel
  change (Bits.rot compat x.val).testBit y.val = true
  rw [Differences.testBit_rot compat small x y]
  exact mask ⟨(y-x).val,(y-x).val_lt⟩ h

end Mod420.Check
