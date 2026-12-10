import Coset390
import Sharp130

namespace Mod390

/-- Every residue class modulo three in a collision-free set contains at most six points. -/
theorem class_le_six (A : Finset V) (hA : ¬ Collision A) (c : Fin 3) :
    (A.filter fun y => y.val%3 = c.val).card ≤ 6 :=
  class_le_six_of_seven (fun _ h => Mod130.collision_of_seven h.ge) A hA c

/-- An unconditional special case of the registered modulus-390 capacity statement. -/
theorem capacity_of_seven_in_class (A : Finset V) (c : Fin 3)
    (heavy : 7 ≤ (A.filter fun y => y.val%3 = c.val).card) :
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 390 ∧ ∃ r < d,
      390/d < ((A.erase a).powerset.filter (fun S => (centeredSum a S).val%d = r)).card :=
  violation_of_heavy_class (fun _ h => Mod130.collision_of_seven h.ge) A c heavy

end Mod390

#print axioms Mod390.class_le_six
#print axioms Mod390.capacity_of_seven_in_class
