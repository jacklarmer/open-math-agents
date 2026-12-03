import Basic

namespace Mod330

/-- Overfilling a residue class modulo a divisor forces two distinct centered
subset sums to agree modulo 330. The quotient of the representative by the
divisor distinguishes all different representatives in one residue class. -/
theorem violation_collision {A : Finset V} (h : CapacityViolation A) : Collision A := by
  rcases h with ⟨a, ha, d, hd, hdvd, r, _, hcount⟩
  let bucket := (A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)
  let quotient := fun S : Finset V => (centeredSum a S).val / d
  have hlarge : (Finset.range (330 / d)).card < bucket.card := by
    simpa only [Finset.card_range] using hcount
  have hmaps : Set.MapsTo quotient (bucket : Set (Finset V))
      (Finset.range (330 / d) : Set ℕ) := by
    intro S _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.div_mul_cancel hdvd]
    exact (centeredSum a S).val_lt
  obtain ⟨S, hS, T, hT, hne, hq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlarge hmaps
  obtain ⟨hsubS, hresS⟩ := Finset.mem_filter.mp hS
  obtain ⟨hsubT, hresT⟩ := Finset.mem_filter.mp hT
  refine ⟨a, ha, S, Finset.mem_powerset.mp hsubS, T, Finset.mem_powerset.mp hsubT, hne, ?_⟩
  apply ZMod.val_injective 330
  change (centeredSum a S).val / d = (centeredSum a T).val / d at hq
  calc
    (centeredSum a S).val = (centeredSum a S).val % d + d * ((centeredSum a S).val / d) :=
      (Nat.mod_add_div _ _).symm
    _ = (centeredSum a T).val % d + d * ((centeredSum a T).val / d) := by rw [hresS, hresT, hq]
    _ = (centeredSum a T).val := Nat.mod_add_div _ _

theorem capacityViolation_iff_collision {A : Finset V} : CapacityViolation A ↔ Collision A :=
  ⟨violation_collision, collision_violation⟩

#print axioms violation_collision
#print axioms capacityViolation_iff_collision

end Mod330
