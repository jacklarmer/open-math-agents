import Capacity390
import Ring390Witness

namespace Mod390

/-- The residues three and five generate the full additive group, since
twice three minus five equals one. -/
theorem generates_of_three_five {A : Finset V} (h3 : 3 ∈ A) (h5 : 5 ∈ A) :
    AddSubgroup.closure (A : Set V) = ⊤ := by
  let G := AddSubgroup.closure (A : Set V)
  have three : (3 : V) ∈ G := AddSubgroup.subset_closure h3
  have five : (5 : V) ∈ G := AddSubgroup.subset_closure h5
  have one : (1 : V) ∈ G := by
    have mem := G.sub_mem (G.add_mem three three) five
    rwa [show (3:V)+3-5=1 by decide] at mem
  apply top_unique
  intro x _
  simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using G.nsmul_mem one x.val

/-- The hypotheses of the projection-capacity problem at cardinality eight,
together with failure of its exact conclusion. -/
def EightCounterexample (A : Finset V) : Prop :=
  A.card = 8 ∧ 0 ∈ A ∧ AddSubgroup.closure (A : Set V) = ⊤ ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) ∧ ¬ OverCapacity A

private theorem counterexample_of_witness {A : Finset V} {k : ℕ}
    (h : Ring390.Witness.Example A k) (h5 : 5 ∈ A) : EightCounterexample A := by
  obtain ⟨hc,h0,h3,_,hn,hu⟩ := h
  refine ⟨hc,h0,generates_of_three_five h3 h5,hn,?_⟩
  intro h_over
  obtain ⟨a,ha,S,hS,T,hT,hne,he⟩ := collision_of_overCapacity h_over
  exact hne (hu a ha S hS T hT he)

theorem eight_counterexample_four_outsiders :
    EightCounterexample Ring390.Witness.fourOutside :=
  counterexample_of_witness Ring390.Witness.fourOutside_example (by decide)

theorem eight_counterexample_five_outsiders :
    EightCounterexample Ring390.Witness.fiveOutside :=
  counterexample_of_witness Ring390.Witness.fiveOutside_example (by decide)

/-- A representative of the independently enumerated eight-point affine orbits
whose pair differences are all nonunits even after projection to Z/130. -/
def noThreeEight : Finset V := {0,2,10,15,50,54,80,210}

theorem eight_counterexample_no_three :
    EightCounterexample noThreeEight ∧
    (∀ a ∈ noThreeEight, ∀ b ∈ noThreeEight, (b-a).val.gcd 130 ≠ 1) := by
  have hc : noThreeEight.card = 8 ∧ (0:V) ∈ noThreeEight ∧ (2:V) ∈ noThreeEight ∧
      (15:V) ∈ noThreeEight := by decide +kernel
  have nonunit : ∀ a ∈ noThreeEight, ∀ b ∈ noThreeEight, ¬ (b-a).val.Coprime 390 := by
    decide +kernel
  have inj : ∀ a ∈ noThreeEight,
      ((noThreeEight.erase a).powerset.image (centeredSum a)).card = (noThreeEight.erase a).powerset.card := by
    decide +kernel
  refine ⟨⟨hc.1,hc.2.1,?_,?_,?_⟩,by decide +kernel⟩
  · let G := AddSubgroup.closure (noThreeEight : Set V)
    have two : (2 : V) ∈ G := AddSubgroup.subset_closure hc.2.2.1
    have fifteen : (15 : V) ∈ G := AddSubgroup.subset_closure hc.2.2.2
    have one : (1 : V) ∈ G := by
      have h := G.sub_mem fifteen (G.nsmul_mem two 7)
      rwa [show (15:V)-7•(2:V)=1 by decide] at h
    apply top_unique
    intro x _
    simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using G.nsmul_mem one x.val
  · intro a ha b hb h
    apply nonunit a ha b hb
    apply (ZMod.isUnit_iff_coprime (b-a).val 390).mp
    simpa only [ZMod.natCast_zmod_val] using h
  · intro h
    obtain ⟨a,ha,S,hS,T,hT,hne,he⟩ := collision_of_overCapacity h
    exact hne ((Finset.card_image_iff.mp (inj a ha)) (Finset.mem_powerset.mpr hS)
      (Finset.mem_powerset.mpr hT) he)

end Mod390

#print axioms Mod390.eight_counterexample_four_outsiders
#print axioms Mod390.eight_counterexample_five_outsiders
#print axioms Mod390.eight_counterexample_no_three
