import Coset390
import Check130Diff

namespace Mod390

theorem outside_zero_coset {u : V} (h : u.val % 3 ≠ 0) (b : Mod130.V) : u ≠ coset 0 b := by
  intro e
  exact h ((coset_range 0 u).mp ⟨b,e.symm⟩)

theorem outside_zero_map {u : V} (h : u.val % 3 ≠ 0) (S : Finset Mod130.V) :
    u ∉ S.map (coset 0) := by
  intro hu
  obtain ⟨b,_,e⟩ := Finset.mem_map.mp hu
  exact outside_zero_coset h b e.symm

theorem zero_subset_map {A : Finset V} {B : Finset Mod130.V}
    (hB : ∀ x ∈ B, coset 0 x ∈ A) {a : Mod130.V} {S : Finset Mod130.V} (hS : S ⊆ B.erase a) :
    S.map (coset 0) ⊆ A.erase (coset 0 a) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hn,hxB⟩ := Finset.mem_erase.mp (hS hx)
  exact Finset.mem_erase.mpr ⟨fun e => hn ((coset 0).injective e), hB _ hxB⟩

theorem mixed_outsider_collision {A : Finset V} {B : Finset Mod130.V}
    (hB : ∀ x ∈ B, coset 0 x ∈ A) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (h1 : u.val % 3 = 1) (h2 : v.val % 3 = 2)
    (cover : ∀ s : Mod130.V, ∃ a ∈ B, Mod130.Differences.Difference a (B.erase a) (s-2*a)) : Collision A := by
  classical
  have hsum : (u+v).val % 3 = 0 := by rw [ZMod.val_add]; omega
  obtain ⟨s,hs⟩ := (coset_range 0 (u+v)).mpr hsum
  change triple s + (0 : Fin 3).val = u+v at hs
  simp only [Fin.val_zero, Nat.cast_zero, add_zero] at hs
  obtain ⟨a,ha,S,hS,T,hT,hd⟩ := cover s
  have h1' : u.val % 3 ≠ 0 := by omega
  have h2' : v.val % 3 ≠ 0 := by omega
  have huv : u ≠ v := by intro h; subst v; omega
  have vout := outside_zero_map h2' T
  have uout : u ∉ insert v (T.map (coset 0)) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨huv,outside_zero_map h1' T⟩
  have zeroapply (b : Mod130.V) : coset 0 b = triple b := by
    change triple b + ((0 : Fin 3).val : V) = triple b
    simp
  have eq := congrArg (fun z => triple z) hd
  simp only [map_sub, two_mul, map_add, hs] at eq
  refine ⟨coset 0 a,hB a ha, S.map (coset 0), zero_subset_map hB hS,
    insert u (insert v (T.map (coset 0))),
    Finset.insert_subset (Finset.mem_erase.mpr ⟨outside_zero_coset h1' a,hu⟩)
      (Finset.insert_subset (Finset.mem_erase.mpr ⟨outside_zero_coset h2' a,hv⟩) (zero_subset_map hB hT)),?_,?_⟩
  · intro e
    exact outside_zero_map h1' S (e ▸ Finset.mem_insert_self u _)
  · change centeredSum (coset 0 a) (S.map (coset 0)) = ∑ z ∈ insert u (insert v (T.map (coset 0))), (z-coset 0 a)
    rw [Finset.sum_insert uout, Finset.sum_insert vout]
    change centeredSum (coset 0 a) (S.map (coset 0)) = (u-coset 0 a)+((v-coset 0 a)+centeredSum (coset 0 a) (T.map (coset 0)))
    rw [centered_coset, centered_coset, zeroapply]
    linear_combination eq

end Mod390

#print axioms Mod390.mixed_outsider_collision
