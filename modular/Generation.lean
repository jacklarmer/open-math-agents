import Basic

namespace Mod330

/-- Translating a generating set containing zero preserves generation after
scaling by a unit. Subtracting the image of zero recovers every scaled generator. -/
theorem affine_generation (A : Finset V) (u : Vˣ) (t : V)
    (hzero : 0 ∈ A) (hgen : AddSubgroup.closure (A : Set V) = ⊤) :
    AddSubgroup.closure ((A.image (fun x : V => (u : V) * (x-t))) : Set V) = ⊤ := by
  let K := AddSubgroup.closure ((A.image (fun x : V => (u : V) * (x-t))) : Set V)
  let scale : V →+ V := {
    toFun := fun x => (u : V) * x
    map_zero' := mul_zero _
    map_add' := fun x y => mul_add _ x y }
  have image_mem (x : V) (hx : x ∈ A) : (u : V) * (x-t) ∈ K :=
    AddSubgroup.subset_closure (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have cover : AddSubgroup.closure (A : Set V) ≤ K.comap scale := by
    apply (AddSubgroup.closure_le (K.comap scale)).mpr
    intro x hx
    change (u : V) * x ∈ K
    have h := K.sub_mem (image_mem x hx) (image_mem 0 hzero)
    convert h using 1
    ring
  rw [hgen] at cover
  apply top_unique
  intro y _
  have h := cover (show ((u⁻¹ : Vˣ) : V) * y ∈ (⊤ : AddSubgroup V) from trivial)
  change (u : V) * (((u⁻¹ : Vˣ) : V) * y) ∈ K at h
  simpa only [← mul_assoc, Units.mul_inv, one_mul] using h

#print axioms affine_generation
end Mod330
