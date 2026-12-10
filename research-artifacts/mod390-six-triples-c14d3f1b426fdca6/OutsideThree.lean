import Coset390

namespace Mod390

/-- Three outsiders use both nonzero residue classes, or a single class contains
three distinct quotient coordinates. -/
theorem outside_three_alternatives {A : Finset V}
    (hthree : (A.filter fun x => x.val % 3 ≠ 0).card = 3) :
    (∃ u ∈ A, ∃ v ∈ A, u.val % 3 = 1 ∧ v.val % 3 = 2) ∨
    (∃ c : Fin 3, c ≠ 0 ∧ ∃ x y z : Mod130.V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      coset c x ∈ A ∧ coset c y ∈ A ∧ coset c z ∈ A) := by
  classical
  by_cases both : ∃ u ∈ A, ∃ v ∈ A, u.val % 3 = 1 ∧ v.val % 3 = 2
  · exact Or.inl both
  right
  let O := A.filter fun x => x.val % 3 ≠ 0
  obtain ⟨a, ha, b, hb, e, he, hab, hae, hbe⟩ :=
    Finset.two_lt_card.mp (show 2 < O.card by change 2 < (A.filter _).card; omega)
  have same (u v : V) (hu : u ∈ O) (hv : v ∈ O) : u.val % 3 = v.val % 3 := by
    obtain ⟨huA, hu0⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvA, hv0⟩ := Finset.mem_filter.mp hv
    change u.val % 3 ≠ 0 at hu0
    change v.val % 3 ≠ 0 at hv0
    by_contra differ
    rcases (show (u.val % 3 = 1 ∧ v.val % 3 = 2) ∨ (v.val % 3 = 1 ∧ u.val % 3 = 2) by omega) with h | h
    · exact both ⟨u, huA, v, hvA, h⟩
    · exact both ⟨v, hvA, u, huA, h⟩
  let c : Fin 3 := ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩
  have ca : a.val % 3 = c.val := rfl
  obtain ⟨x, hx⟩ := (coset_range c a).mpr ca
  obtain ⟨y, hy⟩ := (coset_range c b).mpr (same b a hb ha)
  obtain ⟨z, hz⟩ := (coset_range c e).mpr (same e a he ha)
  have cn : c ≠ 0 := fun hc => (Finset.mem_filter.mp ha).2 (show a.val % 3 = 0 from congrArg Fin.val hc)
  refine ⟨c, cn, x, y, z, ?_, ?_, ?_, hx ▸ (Finset.mem_filter.mp ha).1, hy ▸ (Finset.mem_filter.mp hb).1, hz ▸ (Finset.mem_filter.mp he).1⟩
  · exact fun h => hab (hx.symm.trans ((congrArg (coset c) h).trans hy))
  · exact fun h => hbe (hy.symm.trans ((congrArg (coset c) h).trans hz))
  · exact fun h => hae (hx.symm.trans ((congrArg (coset c) h).trans hz))

/-- Independently of whether both classes occur, some two outsiders give distinct
coordinates in one nonzero coset. -/
theorem outside_three_pair {A : Finset V}
    (hthree : (A.filter fun x => x.val % 3 ≠ 0).card = 3) :
    ∃ c : Fin 3, c ≠ 0 ∧ ∃ x y : Mod130.V, x ≠ y ∧ coset c x ∈ A ∧ coset c y ∈ A := by
  classical
  let O := A.filter fun x => x.val % 3 ≠ 0
  have small : ({1, 2} : Finset ℕ).card < O.card := by rw [show O.card = 3 from hthree]; decide
  have hits : Set.MapsTo (fun x : V => x.val % 3) (O : Set V) (({1, 2} : Finset ℕ) : Set ℕ) := by
    intro x hx
    have hn : x.val % 3 ≠ 0 := (Finset.mem_filter.mp hx).2
    change x.val % 3 ∈ ({1, 2} : Finset ℕ)
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨u, hu, v, hv, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to small hits
  let c : Fin 3 := ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨x, hx⟩ := (coset_range c u).mpr rfl
  obtain ⟨y, hy⟩ := (coset_range c v).mpr heq.symm
  refine ⟨c, (fun h => (Finset.mem_filter.mp hu).2 (show u.val % 3 = 0 from congrArg Fin.val h)),
    x, y, (fun h => hne (hx.symm.trans ((congrArg (coset c) h).trans hy))),
    hx ▸ (Finset.mem_filter.mp hu).1, hy ▸ (Finset.mem_filter.mp hv).1⟩

end Mod390

#print axioms Mod390.outside_three_alternatives
#print axioms Mod390.outside_three_pair
