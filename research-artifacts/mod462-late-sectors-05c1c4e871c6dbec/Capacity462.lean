import Base462

namespace Mod462

/-- The conclusion of the registered modulus-462 projection problem. -/
def OverCapacity (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 462 ∧ ∃ r < d,
    462 / d < ((A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)).card

/-- Choosing the full modulus turns the two colliding subsets into a capacity witness. -/
theorem overCapacity_of_collision {A : Finset V} (h : Collision A) : OverCapacity A := by
  obtain ⟨a,ha,S,hS,T,hT,hne,he⟩ := h
  let r := (centeredSum a S).val
  refine ⟨a,ha,462,by decide,dvd_refl _,r,(centeredSum a S).val_lt,?_⟩
  have smem : S ∈ (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 462 = r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
  have tmem : T ∈ (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 462 = r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,he ▸ Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
  exact Finset.one_lt_card.mpr ⟨S,smem,T,tmem,hne⟩

/-- An overflowing residue class, for any divisor, contains two distinct subsets
with equal full centered sum. The quotient and remainder reconstruct its value. -/
theorem collision_of_overCapacity {A : Finset V} (overflow : OverCapacity A) : Collision A := by
  classical
  rcases overflow with ⟨a,ha,d,hd,hdvd,r,_,large⟩
  let P := (A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)
  have less : (Finset.range (462/d)).card < P.card := by simpa only [Finset.card_range] using large
  have onto : Set.MapsTo (fun S => (centeredSum a S).val/d) (↑P) (↑(Finset.range (462/d))) := by
    intro S _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.div_mul_cancel hdvd]
    exact ZMod.val_lt _
  obtain ⟨S,hs,T,ht,hne,quot⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to less onto
  obtain ⟨hS,rs⟩ := Finset.mem_filter.mp hs
  obtain ⟨hT,rt⟩ := Finset.mem_filter.mp ht
  refine ⟨a,ha,S,Finset.mem_powerset.mp hS,T,Finset.mem_powerset.mp hT,hne,ZMod.val_injective 462 ?_⟩
  have mult := congrArg (fun i : ℕ => d*i) quot
  have ds := Nat.div_add_mod (centeredSum a S).val d
  have dt := Nat.div_add_mod (centeredSum a T).val d
  change d*((centeredSum a S).val/d) = d*((centeredSum a T).val/d) at mult
  change (centeredSum a S).val % d = r at rs
  change (centeredSum a T).val % d = r at rt
  omega

end Mod462

#print axioms Mod462.overCapacity_of_collision
#print axioms Mod462.collision_of_overCapacity
