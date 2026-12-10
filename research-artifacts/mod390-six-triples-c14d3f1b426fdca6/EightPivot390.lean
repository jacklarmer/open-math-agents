import PivotEscape390

namespace Mod390.NoPivot

open Finset

/-- Translation of a generating set containing zero preserves generation after
scaling by a unit. Differences from the image of zero recover all scaled inputs. -/
theorem generating_affine {A : Finset V} (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (u : Vˣ) (t : V) :
    AddSubgroup.closure ((A.map (affineEquiv u t).toEmbedding : Finset V) : Set V) = ⊤ := by
  let H := AddSubgroup.closure ((A.map (affineEquiv u t).toEmbedding : Finset V) : Set V)
  let f : V →+ V := AddMonoidHom.mulLeft (u : V)
  have entry {x : V} (hx : x ∈ A) : (u : V)*(x-t) ∈ H :=
    AddSubgroup.subset_closure (Finset.mem_map_of_mem (affineEquiv u t).toEmbedding hx)
  have sub : AddSubgroup.closure (A : Set V) ≤ H.comap f := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change (u:V)*x ∈ H
    convert H.sub_mem (entry hx) (entry h0) using 1 <;> ring
  rw [hg] at sub
  apply top_unique
  intro y _
  have hy := sub (show (↑u⁻¹ : V)*y ∈ (⊤ : AddSubgroup V) from trivial)
  change (u:V)*((↑u⁻¹ : V)*y) ∈ H at hy
  change y ∈ H
  simpa [← mul_assoc] using hy

private theorem distinct_coordinates {K L : Type} [Ring K] [Nontrivial K]
    [Ring L] [Nontrivial L] (f : V →+* K) (h : V →+* L) (A : Finset V) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) :
    ∃ a ∈ A, ∃ b ∈ A, f (b-a) ≠ 0 ∧ h (b-a) ≠ 0 := by
  have nz {R : Type} [Ring R] [Nontrivial R] (g : V →+* R) : ∃ x ∈ A, g x ≠ 0 := by
    by_contra! all
    have hk := (AddSubgroup.closure_le g.toAddMonoidHom.ker).mpr (fun x hx => all x hx)
    rw [hg] at hk
    have impossible := hk (show (1:V) ∈ (⊤ : AddSubgroup V) from trivial)
    change g 1 = 0 at impossible
    simp at impossible
  obtain ⟨x,hx,fx⟩ := nz f
  obtain ⟨y,hy,hy'⟩ := nz h
  by_cases hx' : h x = 0
  · by_cases fy : f y = 0
    · exact ⟨x,hx,y,hy,by simpa [map_sub,fy] using fx, by simpa [map_sub,hx'] using hy'⟩
    · exact ⟨0,h0,y,hy,by simpa using fy, by simpa using hy'⟩
  · exact ⟨0,h0,x,hx,by simpa using fx, by simpa using hx'⟩

/-- A zero-containing generating compatible set has an affine representative
which contains both zero and one of the residues 5 and 15. -/
theorem normalized_two_pivot (A : Finset V) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (hc : Compatible A) :
    ∃ (u : Vˣ) (t : V) (g : ℕ), g ∈ ({5,15} : Finset ℕ) ∧
      0 ∈ A.map (affineEquiv u t).toEmbedding ∧ (g : V) ∈ A.map (affineEquiv u t).toEmbedding ∧
      Compatible (A.map (affineEquiv u t).toEmbedding) ∧
      AddSubgroup.closure ((A.map (affineEquiv u t).toEmbedding : Finset V) : Set V) = ⊤ := by
  let _ : Nontrivial (ZMod 13) := ⟨⟨0,1,by decide⟩⟩
  obtain ⟨a,ha,b,hb,h2,h13⟩ := distinct_coordinates
    (ZMod.castHom (by decide : 2 ∣ 390) (ZMod 2))
    (ZMod.castHom (by decide : 13 ∣ 390) (ZMod 13)) A h0 hg
  have nz {k : ℕ} [NeZero k] (hd : k ∣ 390) (h : ZMod.castHom hd (ZMod k) (b-a) ≠ 0) :
      (b-a).val%k ≠ 0 := by
    intro hz
    apply h
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  have possible : ∀ i : Fin 390, i.val%2 ≠ 0 → i.val%13 ≠ 0 → i.val.gcd 130 ≠ 1 →
      i.val.gcd 390 ∈ ({5,15} : Finset ℕ) := by decide +kernel
  obtain ⟨u,hu⟩ := unit_scale_gcd390 (b-a)
  exact ⟨u,a,(b-a).val.gcd 390,possible ⟨_,(b-a).val_lt⟩ (nz _ h2) (nz _ h13) (hc a ha b hb),
    mem_map.mpr ⟨a,ha,by change (u:V)*(a-a)=0; simp⟩,mem_map.mpr ⟨b,hb,hu⟩,
    compatible_affine u a hc,generating_affine h0 hg u a⟩

end Mod390.NoPivot

#print axioms Mod390.NoPivot.generating_affine
#print axioms Mod390.NoPivot.normalized_two_pivot
