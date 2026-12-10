import Normalize
import Check130Mixed
import EvenObstruction
import SharpBound

namespace Mod130

/-- Every nonunit configuration has already been excluded. Only the normalized pair
`{0,1}` enters the remaining closed computation. -/
theorem no_seven_of_unit_check (check : Check.verify 1 = true)
    (A : Finset V) (hc : A.card = 7) : ¬ InternalUnique A := by
  intro hu
  obtain ⟨B, hB, hU, h0, h1 | ⟨h2, h15, hnu⟩⟩ :=
    normalize_to_one_or_triple_of_odd (fun hcard huniq _ => Parity.exists_odd hcard huniq) hc hu
  · exact Check.verify_sound (by decide) (by decide) check hB h0 h1 hU
  · exact Check.mixed_excludes hB h0 h2 h15 hU hnu

#print axioms no_seven_of_unit_check

end Mod130
