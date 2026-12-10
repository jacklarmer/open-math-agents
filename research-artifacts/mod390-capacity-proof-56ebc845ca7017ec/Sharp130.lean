import SevenReduction
import SevenClosed1

namespace Mod130

theorem no_seven (B : Finset V) (hcard : B.card = 7) : ¬ InternalUnique B :=
  no_seven_of_unit_check Check.SevenCert.closed1 B hcard

theorem collision_of_seven {B : Finset V} (hcard : 7 ≤ B.card) : Collision B := by
  by_contra hn
  have hU := internalUnique_iff_noCollision.mpr hn
  have small := upper_of_no_seven no_seven hU
  omega

theorem maximum_six :
    IsGreatest {n : ℕ | ∃ B : Finset V, B.card = n ∧ InternalUnique B} 6 :=
  sharp_of_no_seven no_seven

#print axioms no_seven
#print axioms collision_of_seven
#print axioms maximum_six

end Mod130
