import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import DirectSeeds420
import TenTriples420

/-! Two normalized finite families imply the registered modulus-420 capacity statement. -/

namespace Mod420

/-- The two finite normalized families imply the registered projection statement. -/
theorem registeredH3_of_triple_checks (h3 : Direct.TripleCases)
    (h5 : ∀ g b, NoPivot.ThirdSeed g b → ∀ B : Finset V, B.card = 9 →
      ({0, (g : V), b} : Finset V) ⊆ B → NoPivot.Compatible B → Collision B) :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H3 := by
  classical
  intro A size zero gen nonunit
  apply overCapacity_of_collision
  by_cases h : ∃ x ∈ A, ∃ y ∈ A, (y-x).val.gcd 420 = 3
  · obtain ⟨x,hx,y,hy,eq⟩ := h
    exact Direct.collision_of_twenty_two h3 size nonunit hx hy eq
  · exact NoPivot.collision_of_ten_triples h5 A size zero gen nonunit
      (fun x hx y hy eq => h ⟨x,hx,y,hy,eq⟩)

end Mod420

#print axioms Mod420.registeredH3_of_triple_checks
