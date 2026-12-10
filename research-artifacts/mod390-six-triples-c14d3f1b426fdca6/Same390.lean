import Coset390
import Check130Diff

namespace Mod390

private theorem zero_map_sub {A : Finset V} {B S : Finset Mod130.V} {a : Mod130.V}
    (hB : ∀ x ∈ B, coset 0 x ∈ A) (hS : S ⊆ B.erase a) :
    S.map (coset 0) ⊆ A.erase (coset 0 a) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hn, hxB⟩ := Finset.mem_erase.mp (hS hx)
  exact Finset.mem_erase.mpr ⟨fun e => hn ((coset 0).injective e), hB x hxB⟩

/-- A collision-free nine-set with exactly three outsiders has six internally
unique mod-130 coordinates in the zero class. The normalized pair 0,3 maps to 0,1. -/
theorem six_zero_part {A : Finset V} (hc : A.card = 9) (h0 : 0 ∈ A) (h3 : 3 ∈ A)
    (hfree : ¬ Collision A) (hthree : (A.filter fun y => y.val%3 ≠ 0).card = 3) :
    ∃ B : Finset Mod130.V, B.card = 6 ∧ 0 ∈ B ∧ 1 ∈ B ∧ Mod130.InternalUnique B ∧
      ∀ x ∈ B, coset 0 x ∈ A := by
  classical
  let B := Finset.univ.filter fun x : Mod130.V => coset 0 x ∈ A
  have m (x : Mod130.V) : x ∈ B ↔ coset 0 x ∈ A := by simp [B]
  have sub (x : Mod130.V) (hx : x ∈ B) := (m x).mp hx
  have image_eq : B.map (coset 0) = A.filter fun y => y.val%3 = 0 := by
    ext y
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨sub x hx, (coset_range 0 _).mp ⟨x,rfl⟩⟩
    · rintro ⟨hy,h⟩
      obtain ⟨x,rfl⟩ := (coset_range 0 _).mpr h
      exact ⟨x, (m x).mpr hy, rfl⟩
  have count := A.card_filter_add_card_filter_not (fun y => y.val%3 = 0)
  rw [← image_eq, Finset.card_map, hthree, hc] at count
  refine ⟨B, by omega, (m 0).mpr (by exact h0), (m 1).mpr (by exact h3), ?_, sub⟩
  intro a ha S hS T hT hsum
  by_contra hne
  apply hfree
  refine ⟨coset 0 a, sub a ha, S.map (coset 0), zero_map_sub sub hS,
    T.map (coset 0), zero_map_sub sub hT, fun h => hne (Finset.map_inj.mp h), ?_⟩
  rw [centered_coset, centered_coset, hsum]

private theorem nonzero_coset_separate {c : Fin 3} (hc : c ≠ 0) (x y : Mod130.V) :
    coset c x ≠ coset 0 y := by
  intro eq
  have e := congrArg ZMod.val eq
  rw [coset_val, coset_val] at e
  have hcn : c.val ≠ 0 := fun h => hc (Fin.ext h)
  have bound := c.isLt
  change 3*x.val + c.val = 3*y.val + 0 at e
  omega

/-- Distinct outsiders in one residue class force their quotient-coordinate
difference to be absent from every signed centered-sum difference set. -/
theorem same_class_missing {A : Finset V} {B : Finset Mod130.V} (hfree : ¬ Collision A)
    (hB : ∀ x ∈ B, coset 0 x ∈ A) {c : Fin 3} (hc : c ≠ 0)
    {u v : Mod130.V} (hu : coset c u ∈ A) (hv : coset c v ∈ A) (hne : u ≠ v) :
    ∀ a ∈ B, ¬ Mod130.Differences.Difference a (B.erase a) (v-u) := by
  rintro a ha ⟨S,hS,T,hT,hDiff⟩
  have notmap (x : Mod130.V) (U : Finset Mod130.V) : coset c x ∉ U.map (coset 0) := by
    intro h
    obtain ⟨y,_,eq⟩ := Finset.mem_map.mp h
    exact nonzero_coset_separate hc x y eq.symm
  have diff : centeredSum (coset 0 a) (S.map (coset 0)) -
      centeredSum (coset 0 a) (T.map (coset 0)) = coset c v - coset c u := by
    rw [centered_coset, centered_coset, ← map_sub, hDiff, map_sub]
    change triple v - triple u = (triple v + c.val) - (triple u + c.val)
    abel
  apply hfree
  refine ⟨coset 0 a, hB a ha, insert (coset c u) (S.map (coset 0)),
    Finset.insert_subset (Finset.mem_erase.mpr ⟨nonzero_coset_separate hc u a,hu⟩) (zero_map_sub hB hS),
    insert (coset c v) (T.map (coset 0)),
    Finset.insert_subset (Finset.mem_erase.mpr ⟨nonzero_coset_separate hc v a,hv⟩) (zero_map_sub hB hT), ?_,?_⟩
  · intro eq
    have hm : coset c u ∈ insert (coset c v) (T.map (coset 0)) :=
      eq ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hm).elim (fun h => hne ((coset c).injective h)) (notmap u T)
  · simp only [centeredSum, Finset.sum_insert (notmap u S), Finset.sum_insert (notmap v T)]
    change (coset c u - coset 0 a) + centeredSum (coset 0 a) (S.map (coset 0)) =
      (coset c v - coset 0 a) + centeredSum (coset 0 a) (T.map (coset 0))
    linear_combination diff

end Mod390

#print axioms Mod390.six_zero_part
#print axioms Mod390.same_class_missing
