import CapacityJoin390
import Ring390FourSound

namespace Mod390

/-- The two independent kernel certificates attach here. The only
assumptions are the fixed four-outsider Boolean and its complementary
generating-set implication in the projection to Z/130. -/
theorem registry_of_certificates (four : Ring390.Four.verify = true)
    (complement : ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      (∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 130 ≠ 1) → Collision A)
    (A : Finset V) (hc : A.card = 9) (h0 : 0 ∈ A) (hg : AddSubgroup.closure (A : Set V) = ⊤)
    (hn : ∀ x ∈ A, ∀ y ∈ A, ¬ IsUnit (y-x)) : OverCapacity A := by
  apply capacity_of_cases _ _ A hc h0 hg hn
  · intro B hB zero three nonunit outside
    exact Ring390.Four.verify_sound four hB zero three outside nonunit
  · intro B hB zero gen nonunit h3
    apply complement B hB zero gen
    intro x hx y hy
    let z := y-x
    have table : ∀ i : Fin 390, i.val.gcd 390 ≠ 1 → i.val.gcd 390 ≠ 3 → i.val.gcd 130 ≠ 1 := by
      decide +kernel
    apply table ⟨z.val,z.val_lt⟩ _ (h3 x hx y hy)
    intro hcop
    apply nonunit x hx y hy
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val 390).mpr hcop

end Mod390

#print axioms Mod390.registry_of_certificates
