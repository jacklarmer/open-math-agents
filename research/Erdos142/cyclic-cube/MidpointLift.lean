import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic.Abel

/-!
# Adding a progression-free set in one new fibre

The map `π` projects a lifted group to its quotient. The old set projects into `D`,
and every added point projects to `q`. When `q` lies outside `2D − D` (here the two
copies of the first digit are equal), the only mixed triples to test have two old
endpoints and a new midpoint. Doubling must distinguish `q` from old digits, as
it does in a cyclic group of odd order.
-/

namespace CyclicMidpointLift

/-- It is necessary and sufficient to exclude the doubled new points from the
sumsets of pairs of old fibres whose projections add to `q+q`. -/
theorem free_union_iff_matched_midpoint_holes {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (π : A →+ B) (s t : Set A) (D : Set B) (q : B)
    (oldFree : ThreeAPFree s) (newFree : ThreeAPFree t)
    (oldProj : ∀ a ∈ s, π a ∈ D) (newProj : ∀ a ∈ t, π a = q)
    (endpoint : ∀ u ∈ D, ∀ v ∈ D, q ≠ v+v-u)
    (separate : ∀ u ∈ D, q+q ≠ u+u) :
    ThreeAPFree (s ∪ t) ↔
      ∀ a ∈ s, ∀ c ∈ s, π a + π c = q+q → ∀ b ∈ t, a+c ≠ b+b := by
  have outside : q ∉ D := by
    intro h
    exact endpoint q h q h (by abel)
  have noEndpoint (u v : B) (hu : u ∈ D) (hv : v ∈ D) (e : u+q = v+v) : False := by
    apply endpoint u hu v hv
    rw [← e]
    abel
  constructor
  · intro free a ha c hc _ b hb eq
    have ab := free (Or.inl ha) (Or.inr hb) (Or.inl hc) eq
    exact outside (newProj b hb ▸ ab ▸ oldProj a ha)
  · intro holes a ha b hb c hc eq
    have proj : π a + π c = π b + π b := by simpa only [map_add] using congrArg π eq
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact oldFree ha hb hc eq
    · rw [newProj c hc] at proj
      exact (noEndpoint _ _ (oldProj a ha) (oldProj b hb) proj).elim
    · rw [newProj b hb] at proj
      exact (holes a ha c hc proj b hb eq).elim
    · rw [newProj c hc, newProj b hb] at proj
      exact (outside ((add_right_cancel proj) ▸ oldProj a ha)).elim
    · rw [newProj a ha, add_comm q] at proj
      exact (noEndpoint _ _ (oldProj c hc) (oldProj b hb) proj).elim
    · rw [newProj a ha, newProj c hc] at proj
      exact (separate _ (oldProj b hb) proj).elim
    · rw [newProj a ha, newProj b hb] at proj
      exact (outside ((add_left_cancel proj) ▸ oldProj c hc)).elim
    · exact newFree ha hb hc eq

end CyclicMidpointLift
