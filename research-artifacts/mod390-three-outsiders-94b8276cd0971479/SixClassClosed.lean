import SixClass390
import ExceptionClosed
import Capacity390

namespace Mod390

/-- A pair of difference gcd 3 in a six-element residue class forces a
centered subset-sum collision in the original unnormalized nine-set. -/
theorem collision_of_six_in_class {A : Finset V} (hcard : A.card = 9)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hgcd : (b-a).val.gcd 390 = 3)
    (hclass : (A.filter fun x => x.val%3 = a.val%3).card = 6) : Collision A :=
  six_in_class_of_checked Mod130.Except.Cert.closed hcard ha hb hgcd hclass

/-- Under the six-class condition this is the precise projected-cardinality
conclusion of the registered modulus-390 statement. -/
theorem overCapacity_of_six_in_class {A : Finset V} (hcard : A.card = 9)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hgcd : (b-a).val.gcd 390 = 3)
    (hclass : (A.filter fun x => x.val%3 = a.val%3).card = 6) : OverCapacity A :=
  overCapacity_of_collision (collision_of_six_in_class hcard ha hb hgcd hclass)

end Mod390

#print axioms Mod390.collision_of_six_in_class
#print axioms Mod390.overCapacity_of_six_in_class
