import Affine390

namespace Mod390.NoPivot

open Finset

def Compatible (A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 130 ≠ 1

private abbrev mod2 := ZMod.castHom (by decide : 2 ∣ 390) (ZMod 2)
private abbrev mod13 := ZMod.castHom (by decide : 13 ∣ 390) (ZMod 13)

private theorem generates_nonzero {K : Type*} [Ring K] [Nontrivial K] (f : V →+* K)
    (A : Finset V) (hg : AddSubgroup.closure (A : Set V) = ⊤) : ∃ x ∈ A, f x ≠ 0 := by
  by_contra! none
  have hk : AddSubgroup.closure (A : Set V) ≤ f.toAddMonoidHom.ker :=
    (AddSubgroup.closure_le _).mpr (fun x hx => none x hx)
  rw [hg] at hk
  have bad := hk (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
  change f 1 = 0 at bad
  simp at bad

private theorem cross_pair (A : Finset V) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) :
    ∃ a ∈ A, ∃ b ∈ A, mod2 (b-a) ≠ 0 ∧ mod13 (b-a) ≠ 0 := by
  let _ : Nontrivial (ZMod 13) := ⟨⟨0,1,by decide⟩⟩
  obtain ⟨y,hy,hy2⟩ := generates_nonzero mod2 A hg
  obtain ⟨z,hz,hz13⟩ := generates_nonzero mod13 A hg
  by_cases hy13 : mod13 y = 0
  · by_cases hz2 : mod2 z = 0
    · refine ⟨y,hy,z,hz,?_,?_⟩
      · simpa [map_sub,hz2] using hy2
      · simpa [map_sub,hy13] using hz13
    · exact ⟨0,h0,z,hz,by simpa using hz2,by simpa using hz13⟩
  · exact ⟨0,h0,y,hy,by simpa using hy2,by simpa using hy13⟩

private theorem gcd130_scale (u : Vˣ) (x : V) :
    ((u : V)*x).val.gcd 130 = x.val.gcd 130 := by
  have reduce (k : ℕ) : (k%390).gcd 130 = k.gcd 130 := Nat.ModEq.gcd_eq
    (show (k%390) ≡ k [MOD 130] by simp only [Nat.ModEq, Nat.mod_mod_of_dvd _ (by decide : 130 ∣ 390)])
  rw [ZMod.val_mul, reduce]
  exact Nat.Coprime.gcd_mul_left_cancel x.val
    ((ZMod.val_coe_unit_coprime u).of_dvd_right (by decide : 130 ∣ 390))

private theorem pivot_values (z : V) (h2 : mod2 z ≠ 0) (h13 : mod13 z ≠ 0)
    (hc : z.val.gcd 130 ≠ 1) : z.val.gcd 390 ∈ ({5,15} : Finset ℕ) := by
  have check : ∀ i : Fin 390, i.val%2 ≠ 0 → i.val%13 ≠ 0 → i.val.gcd 130 ≠ 1 →
      i.val.gcd 390 ∈ ({5,15} : Finset ℕ) := by decide +kernel
  have nz {k : ℕ} [NeZero k] (hd : k ∣ 390) (h : ZMod.castHom hd (ZMod k) z ≠ 0) :
      z.val%k ≠ 0 := by
    intro hz
    apply h
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  exact check ⟨z.val,z.val_lt⟩ (nz _ h2) (nz _ h13) hc

/-- A generating nine-set containing zero with every pair difference nonunit
modulo 130 normalizes to one of two affine pivot classes in Z/390. -/
theorem collision_of_two_pivots
    (checked : ∀ g ∈ ({5,15} : Finset ℕ), ∀ B : Finset V, B.card=9 →
      0∈B → (g : V)∈B → Compatible B → Collision B)
    (A : Finset V) (hc : A.card=9) (h0 : 0∈A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (hA : Compatible A) : Collision A := by
  obtain ⟨a,ha,b,hb,h2,h13⟩ := cross_pair A h0 hg
  have hp := pivot_values (b-a) h2 h13 (hA a ha b hb)
  obtain ⟨u,hu⟩ := unit_scale_gcd390 (b-a)
  let e := affineEquiv u a
  apply (collision_affine u a A).mp
  apply checked ((b-a).val.gcd 390) hp (A.map e.toEmbedding) (by simpa using hc)
  · exact mem_map.mpr ⟨a,ha,by change (u:V)*(a-a)=0; simp⟩
  · exact mem_map.mpr ⟨b,hb,hu⟩
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hj
    change ((u:V)*(z-a)-(u:V)*(x-a)).val.gcd 130 ≠ 1
    have eq : (u:V)*(z-a)-(u:V)*(x-a) = (u:V)*(z-x) := by ring
    rw [eq, gcd130_scale]
    exact hA x hx z hz

end Mod390.NoPivot

#print axioms Mod390.NoPivot.collision_of_two_pivots
