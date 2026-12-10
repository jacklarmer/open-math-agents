import Capacity462

namespace Mod462

set_option maxRecDepth 100000

/-- Candidates outside the multiples of three in a normalized set containing 0 and 3. -/
def outsiderPool : Finset V := Finset.univ.filter fun x : V =>
  x.val % 3 ≠ 0 ∧ ¬x.val.Coprime 462 ∧ ¬(x-3).val.Coprime 462

theorem outsider_pool_criterion (x : V) : x ∈ outsiderPool ↔ x.val % 3 ≠ 0 ∧
    ((x.val % 2 = 1 ∧ (x.val % 7 = 0 ∨ x.val % 11 = 0)) ∨
      (x.val % 2 = 0 ∧ (x.val % 7 = 3 ∨ x.val % 11 = 3))) := by
  revert x
  decide +kernel

theorem outsider_pool_cells : outsiderPool.card = 68 ∧
    ∀ p : Fin 2, ∀ r : Fin 2,
      (outsiderPool.filter fun x => x.val%2 = p.val ∧ x.val%3 = r.val+1).card = 17 := by
  decide +kernel

theorem normalized_outsiders_subset {A : Finset V} (h0 : 0 ∈ A) (h3 : 3 ∈ A)
    (nonunit : ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) :
    A.filter (fun x => x.val%3 ≠ 0) ⊆ outsiderPool := by
  intro x hx
  obtain ⟨hA,ho⟩ := Finset.mem_filter.mp hx
  have cp (y : V) (hy : ¬IsUnit y) : ¬ y.val.Coprime 462 := by
    intro h
    apply hy
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime y.val 462).mpr h
  have n0 : ¬ IsUnit x := by simpa only [sub_zero] using nonunit 0 h0 x hA
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,cp x n0,cp _ (nonunit 3 h3 x hA)⟩

def eightSixOutside : Finset V := {0,3,7,35,121,209,275,451}

/-- Reducing nine to eight in the original capacity condition fails even with the fixed
gcd-three pair and six of the eight points outside its class. -/
theorem eight_six_outside_sharp :
    eightSixOutside.card = 8 ∧ 0 ∈ eightSixOutside ∧ 3 ∈ eightSixOutside ∧
    (eightSixOutside.filter (fun x => x.val%3 ≠ 0)).card = 6 ∧
    AddSubgroup.closure (eightSixOutside : Set V) = ⊤ ∧
    (∀ a ∈ eightSixOutside, ∀ b ∈ eightSixOutside, ¬ IsUnit (b-a)) ∧
    ¬ OverCapacity eightSixOutside := by
  have counts : eightSixOutside.card = 8 ∧ 0 ∈ eightSixOutside ∧ 3 ∈ eightSixOutside ∧
      (eightSixOutside.filter (fun x => x.val%3 ≠ 0)).card = 6 := by decide +kernel
  have h7 : (7 : V) ∈ eightSixOutside := by decide +kernel
  have gcds : ∀ a ∈ eightSixOutside, ∀ b ∈ eightSixOutside, ¬ (b-a).val.Coprime 462 := by
    decide +kernel
  have injects : ∀ a ∈ eightSixOutside,
      ((eightSixOutside.erase a).powerset.image (centeredSum a)).card =
        (eightSixOutside.erase a).powerset.card := by decide +kernel
  refine ⟨counts.1,counts.2.1,counts.2.2.1,counts.2.2.2,?_,?_,?_⟩
  · let G := AddSubgroup.closure (eightSixOutside : Set V)
    have three : (3 : V) ∈ G := AddSubgroup.subset_closure counts.2.2.1
    have seven : (7 : V) ∈ G := AddSubgroup.subset_closure h7
    have one : (1 : V) ∈ G := by
      have h := G.sub_mem seven (G.add_mem three three)
      rwa [show (7:V)-(3+3)=1 by decide] at h
    apply top_unique
    intro x _
    simpa only [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] using G.nsmul_mem one x.val
  · intro a ha b hb hu
    apply gcds a ha b hb
    apply (ZMod.isUnit_iff_coprime (b-a).val 462).mp
    simpa only [ZMod.natCast_zmod_val] using hu
  · intro overflow
    obtain ⟨a,ha,S,hS,T,hT,hne,eq⟩ := collision_of_overCapacity overflow
    exact hne ((Finset.card_image_iff.mp (injects a ha)) (Finset.mem_powerset.mpr hS)
      (Finset.mem_powerset.mpr hT) eq)

end Mod462

#print axioms Mod462.outsider_pool_criterion
#print axioms Mod462.outsider_pool_cells
#print axioms Mod462.normalized_outsiders_subset
#print axioms Mod462.eight_six_outside_sharp
