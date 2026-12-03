import GlobalPivot
import GridArithmetic

namespace Mod330

/-- Opposite parity rules out the only smaller nontrivial gcd, namely two. -/
theorem cross_three_of_bad {A : Finset V} (hA : Bad A) : CrossGcdMin A 3 := by
  intro t ht hte x hx hxo
  have evenFalse : (x-t).val % 2 ≠ 0 := by
    intro h
    have eq := (grid_sub_mod_iff t x (by decide : 2 ∣ 330)).1 h
    omega
  have hod : Odd (x-t).val := Nat.odd_iff.mpr (by omega)
  have gc := odd_nonunit_gcd330 hod (hA.2.2.2.1 t ht x hx)
  simp only [Finset.mem_insert,Finset.mem_singleton] at gc
  omega

#print axioms cross_three_of_bad
end Mod330
