import CensusCheck462

namespace Mod462.Census

theorem append_checked {a b : List (List V)}
    (left : ∀ x ∈ a, properties x) (right : ∀ x ∈ b, properties x) :
    ∀ x ∈ a ++ b, properties x :=
  fun x hx => (List.mem_append.mp hx).elim (left x) (right x)

end Mod462.Census

#print axioms Mod462.Census.append_checked
