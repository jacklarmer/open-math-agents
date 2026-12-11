import DirectSeeds462
import TripleSound462

namespace Mod462.Direct

/-- A single closed Boolean covers the seventeen orbits of the third point. -/
def checkGcdThree : Bool :=
  seeds.all fun b => Triples.verifyTriple Triples.nonunit462 3 b

theorem collision_of_checked (hcheck : checkGcdThree = true) {A : Finset V}
    (hc : A.card = 9) (hn : NonunitPairs A) {a b : V} (ha : a ∈ A) (hb : b ∈ A)
    (hg : (b-a).val.gcd 462 = 3) : Collision A := by
  apply collision_of_seventeen _ hc hn ha hb hg
  intro x hseed B hcard h0 h3 hx allowed
  obtain ⟨hx0,hx3⟩ := seed_ne_fixed hseed
  exact Triples.verify_sound (g := 3) (by decide) (by decide) hx0 hx3
    (List.all_eq_true.mp hcheck x.val hseed) hcard h0 h3 hx (Triples.allowed_nonunit allowed)

theorem overCapacity_of_checked (hcheck : checkGcdThree = true) {A : Finset V}
    (hc : A.card = 9) (hn : NonunitPairs A) {a b : V} (ha : a ∈ A) (hb : b ∈ A)
    (hg : (b-a).val.gcd 462 = 3) : OverCapacity A :=
  overCapacity_of_collision (collision_of_checked hcheck hc hn ha hb hg)

#print axioms collision_of_checked
#print axioms overCapacity_of_checked

end Mod462.Direct
