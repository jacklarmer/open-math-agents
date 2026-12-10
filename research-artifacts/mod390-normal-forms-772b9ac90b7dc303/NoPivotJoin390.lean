import CapacityJoin390
import NoPivotTransfer
import Ring390FourSound

namespace Mod390

/-- For a nonunit residue of Z/390, a unit image in Z/130 means that
the gcd with 390 is exactly three. -/
theorem gcd130_ne_one {z : V} (hn : ¬ IsUnit z) (h3 : z.val.gcd 390 ≠ 3) :
    z.val.gcd 130 ≠ 1 := by
  have table : ∀ i : Fin 390, i.val.gcd 390 ≠ 1 → i.val.gcd 390 ≠ 3 → i.val.gcd 130 ≠ 1 := by
    decide +kernel
  apply table ⟨z.val,z.val_lt⟩ _ h3
  intro hcop
  apply hn
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val 390).mpr hcop

/-- Use the two-pivot transfer without placing any condition modulo 130
in the registered problem's hypotheses. -/
theorem no_three_of_two_pivots
    (checked : ∀ g ∈ ({5,15} : Finset ℕ), ∀ B : Finset V, B.card = 9 →
      0 ∈ B → (g : V) ∈ B → NoPivot.Compatible B → Collision B) : NoThreeCase := by
  intro A hc h0 hg hn h3
  apply NoPivot.collision_of_two_pivots checked A hc h0 hg
  intro a ha b hb
  exact gcd130_ne_one (hn a ha b hb) (h3 a ha b hb)

/-- Direct adapter from the Boolean four-outsider computation to its
mathematical contract in the modulus-390 capacity theorem. -/
theorem four_outside_of_verified (h : Ring390.Four.verify = true) : FourOutsideCase :=
  fun _ hc h0 h3 hn hfour => Ring390.Four.verify_sound h hc h0 h3 hfour hn

/-- A closed four-outsider Boolean and the two normalized pivot implications
suffice for the official capacity conclusion. -/
theorem capacity_from_normal_forms (four : Ring390.Four.verify = true)
    (pivots : ∀ g ∈ ({5,15} : Finset ℕ), ∀ B : Finset V, B.card = 9 →
      0 ∈ B → (g : V) ∈ B → NoPivot.Compatible B → Collision B)
    (A : Finset V) (hc : A.card = 9) (h0 : 0 ∈ A) (hg : AddSubgroup.closure (A : Set V) = ⊤)
    (hn : ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) : OverCapacity A :=
  capacity_of_cases (four_outside_of_verified four) (no_three_of_two_pivots pivots) A hc h0 hg hn

end Mod390

#print axioms Mod390.gcd130_ne_one
#print axioms Mod390.no_three_of_two_pivots
#print axioms Mod390.four_outside_of_verified
#print axioms Mod390.capacity_from_normal_forms
