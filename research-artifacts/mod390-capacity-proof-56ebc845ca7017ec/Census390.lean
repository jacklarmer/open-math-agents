import OrbitCheck390
import Threshold390

namespace Mod390.Census

/-- A fast finite check for an eight-point obstruction. All canonical
representatives in the census contain 2 and an odd residue. -/
def properties (xs : List V) : Prop :=
  xs.toFinset.card = 8 ∧ 0 ∈ xs ∧ 2 ∈ xs ∧
    (∃ a ∈ xs, a - (a.val/2) • (2:V) = 1) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, (b-a).val.gcd 390 ≠ 1) ∧
    OrbitCheck.collisionCheck xs = true

instance propertiesDecidable (xs : List V) : Decidable (properties xs) := by
  unfold properties
  infer_instance

theorem sound {xs : List V} (h : properties xs) : EightCounterexample xs.toFinset ∧ ¬ Collision xs.toFinset := by
  obtain ⟨hc,h0,h2,⟨a,ha,ha1⟩,compat,check⟩ := h
  have hn := OrbitCheck.no_collision_of_check check
  refine ⟨⟨hc,List.mem_toFinset.mpr h0,?_,?_,fun h_over => hn (collision_of_overCapacity h_over)⟩,hn⟩
  · let G := AddSubgroup.closure (xs.toFinset : Set V)
    have two : (2:V) ∈ G := AddSubgroup.subset_closure (List.mem_toFinset.mpr h2)
    have mem : a ∈ G := AddSubgroup.subset_closure (List.mem_toFinset.mpr ha)
    have one : (1:V) ∈ G := ha1 ▸ G.sub_mem mem (G.nsmul_mem two (a.val/2))
    apply top_unique
    intro x _
    simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using G.nsmul_mem one x.val
  · intro x hx y hy u
    apply compat x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
    apply (ZMod.isUnit_iff_coprime (y-x).val 390).mp
    simpa only [ZMod.natCast_zmod_val] using u

end Mod390.Census

#print axioms Mod390.Census.sound
