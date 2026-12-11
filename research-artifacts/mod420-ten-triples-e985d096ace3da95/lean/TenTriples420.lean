import Affine420

/-! Ten affine representatives for the complementary modulus-420 case.
Specialized from jacklarmer's size-independent normalization in the signed
modulus-462 archive at commit df3a1c1bf30fa586ddf6d570943881b003fd567c.
The earlier numerical pruning of all four moduli is credited to holoiii,
parent desk note 610354. Here the unit stabilizer depends on the pivot. -/

namespace Mod420

namespace NoPivot

open Finset

def Compatible (A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 140 ≠ 1

theorem compatible_affine (u : Vˣ) (t : V) {B : Finset V} (hB : Compatible B) :
    Compatible (B.map (affineEquiv u t).toEmbedding) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hj
  change ((u:V)*(z-t)-(u:V)*(x-t)).val.gcd 140 ≠ 1
  have eq : (u:V)*(z-t)-(u:V)*(x-t) = (u:V)*(z-x) := by ring
  have reduce (k : ℕ) : (k%420).gcd 140 = k.gcd 140 := Nat.ModEq.gcd_eq
    (show (k%420) ≡ k [MOD 140] by simp only [Nat.ModEq, Nat.mod_mod_of_dvd _ (by decide : 140 ∣ 420)])
  rw [eq, ZMod.val_mul, reduce, Nat.Coprime.gcd_mul_left_cancel _ ((ZMod.val_coe_unit_coprime u).of_dvd_right (by decide : 140 ∣ 420))]
  exact hB x hx z hz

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
    convert H.sub_mem (entry hx) (entry h0) using 1; ring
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
  let _ : Nontrivial (ZMod 7) := ⟨⟨0,1,by decide⟩⟩
  obtain ⟨a,ha,b,hb,h2,h7⟩ := distinct_coordinates
    (ZMod.castHom (by decide : 2 ∣ 420) (ZMod 2))
    (ZMod.castHom (by decide : 7 ∣ 420) (ZMod 7)) A h0 hg
  have nz {k : ℕ} [NeZero k] (hd : k ∣ 420) (h : ZMod.castHom hd (ZMod k) (b-a) ≠ 0) :
      (b-a).val%k ≠ 0 := by
    intro hz
    apply h
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  have possible : ∀ i : Fin 420, i.val%2 ≠ 0 → i.val%7 ≠ 0 → i.val.gcd 140 ≠ 1 →
      i.val.gcd 420 ∈ ({5,15} : Finset ℕ) := by decide +kernel
  obtain ⟨u,hu⟩ := unit_scale_gcd420 (b-a)
  exact ⟨u,a,(b-a).val.gcd 420,possible ⟨_,(b-a).val_lt⟩ (nz _ h2) (nz _ h7) (hc a ha b hb),
    mem_map.mpr ⟨a,ha,by change (u:V)*(a-a)=0; simp⟩,mem_map.mpr ⟨b,hb,hu⟩,
    compatible_affine u a hc,generating_affine h0 hg u a⟩

/-- Representatives after fixing and orienting the pivot pair. -/
def ThirdSeed (g : ℕ) (b : V) : Prop :=
  (g = 5 ∧ b ∈ ({12,26,54,68,82,124} : Finset V)) ∨
  (g = 15 ∧ b ∈ ({8,22,36,78} : Finset V))

private def unit5 (i : Fin 8) : Vˣ :=
  match i with
  | 0 => 1
  | 1 => ZMod.unitOfCoprime 169 (by decide)
  | 2 => ZMod.unitOfCoprime 253 (by decide)
  | 3 => ZMod.unitOfCoprime 337 (by decide)
  | 4 => 1
  | 5 => ZMod.unitOfCoprime 169 (by decide)
  | 6 => ZMod.unitOfCoprime 253 (by decide)
  | 7 => ZMod.unitOfCoprime 337 (by decide)

private def unit15 (i : Fin 8) : Vˣ :=
  match i with
  | 0 => 1
  | 1 => ZMod.unitOfCoprime 29 (by decide)
  | 2 => ZMod.unitOfCoprime 113 (by decide)
  | 3 => ZMod.unitOfCoprime 169 (by decide)
  | 4 => ZMod.unitOfCoprime 197 (by decide)
  | 5 => ZMod.unitOfCoprime 253 (by decide)
  | 6 => ZMod.unitOfCoprime 281 (by decide)
  | 7 => ZMod.unitOfCoprime 337 (by decide)

private def pivotUnit (g : ℕ) (i : Fin 8) : Vˣ := if g=5 then unit5 i else unit15 i

private theorem pivotUnit_fix {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ)) (i : Fin 8) :
    (pivotUnit g i : V) * (g : V) = (g : V) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> fin_cases i <;> decide

private theorem third_orbit {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ)) :
    ∀ z : V, z.val % 5 ≠ 0 → z.val.gcd 140 ≠ 1 → (z - (g : V)).val.gcd 140 ≠ 1 →
      ∃ i : Fin 8, ThirdSeed g ((pivotUnit g i : V) * z) ∨
        ThirdSeed g ((pivotUnit g i : V) * ((g : V) - z)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> unfold ThirdSeed <;> decide +kernel

/-- Multiplication by a unit fixes the normalized pivot. Composing with reflection
in the midpoint exchanges the two pivot residues and gives the other orientation. -/
theorem normalize_third_point {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ))
    {B : Finset V} (h0 : 0 ∈ B) (hp : (g : V) ∈ B) (compatible : Compatible B)
    {z : V} (hz : z ∈ B) (h5 : z.val % 5 ≠ 0) :
    ∃ (u : Vˣ) (t b : V), ThirdSeed g b ∧
      0 ∈ B.map (affineEquiv u t).toEmbedding ∧
      (g : V) ∈ B.map (affineEquiv u t).toEmbedding ∧
      b ∈ B.map (affineEquiv u t).toEmbedding := by
  have hc : z.val.gcd 140 ≠ 1 := by simpa using compatible 0 h0 z hz
  obtain ⟨i, hi | hi⟩ := third_orbit hg z h5 hc (compatible _ hp z hz)
  · let u := pivotUnit g i
    refine ⟨u, 0, (u : V) * z, hi, ?_, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨0, h0, by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨g, hp, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
    · exact Finset.mem_map.mpr ⟨z, hz, by simp [affineEquiv]⟩
  · let u := pivotUnit g i
    refine ⟨-u, g, (u : V) * ((g : V) - z), hi, ?_, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨g, hp, by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨0, h0, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
    · refine Finset.mem_map.mpr ⟨z, hz, ?_⟩
      change (-u : Vˣ).val * (z - (g : V)) = (u : V) * ((g : V) - z)
      rw [Units.val_neg]
      ring

private theorem has_nonmultiple_five (B : Finset V)
    (generates : AddSubgroup.closure (B : Set V) = ⊤) :
    ∃ x ∈ B, x.val % 5 ≠ 0 := by
  let f := ZMod.castHom (by decide : 5 ∣ 420) (ZMod 5)
  by_contra! all_zero
  have in_kernel : AddSubgroup.closure (B : Set V) ≤ f.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change ZMod.castHom (by decide : 5 ∣ 420) (ZMod 5) x = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]
    exact all_zero x hx
  rw [generates] at in_kernel
  have one := in_kernel (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
  change f 1 = 0 at one
  exact (by decide : (1 : ZMod 5) ≠ 0) (by simpa using one)

private theorem affine_map_twice (A : Finset V) (u v : Vˣ) (t s : V) :
    (A.map (affineEquiv u t).toEmbedding).map (affineEquiv v s).toEmbedding =
      A.map (affineEquiv (v * u) (t + (↑u⁻¹ : V) * s)).toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext x
  change (v : V) * ((u : V) * (x - t) - s) =
    ((v : V) * (u : V)) * (x - (t + (↑u⁻¹ : V) * s))
  have inv_mul : (u : V) * (↑u⁻¹ : V) = 1 := u.mul_inv
  calc
    _ = (v : V) * ((u : V) * (x - t) - 1 * s) := by rw [one_mul]
    _ = _ := by rw [← inv_mul]; ring

/-- Any generating, zero-containing compatible set is affinely equivalent to a set
containing one of the ten designated triples. Its size and collision behavior are arbitrary. -/
theorem exists_affine_third_seed (A : Finset V) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (hA : Compatible A) :
    ∃ (u : Vˣ) (t : V) (g : ℕ) (b : V), ThirdSeed g b ∧
      ({0, (g : V), b} : Finset V) ⊆ A.map (affineEquiv u t).toEmbedding := by
  obtain ⟨u,t,g,hp,hzero,hpivot,hcomp,hgen⟩ := normalized_two_pivot A h0 hg hA
  obtain ⟨z,hz,h5⟩ := has_nonmultiple_five _ hgen
  obtain ⟨v,s,b,hseed,hz',hg',hb'⟩ := normalize_third_point hp hzero hpivot hcomp hz h5
  refine ⟨v * u, t + (↑u⁻¹ : V) * s, g, b, hseed, ?_⟩
  rw [← affine_map_twice A u v t s]
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro hz' (And.intro hg' hb')


/-- The official nonunit assumption and the absence of a pair of gcd three force compatibility. -/
theorem compatible_of_no_three {A : Finset V} (nonunit : ∀ x ∈ A, ∀ y ∈ A, ¬IsUnit (y-x))
    (noThree : ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 420 ≠ 3) : Compatible A := by
  have check : ∀ i : Fin 420, ¬ i.val.Coprime 420 → i.val.gcd 420 ≠ 3 →
      i.val.gcd 140 ≠ 1 := by decide +kernel
  intro x hx y hy
  apply check ⟨(y-x).val, (y-x).val_lt⟩ _ (noThree x hx y hy)
  intro h
  apply nonunit x hx y hy
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (y-x).val 420).mpr h

/-- Ten normalized triples suffice for the entire complementary nine-point branch. -/
theorem collision_of_ten_triples
    (checked : ∀ g b, ThirdSeed g b → ∀ B : Finset V, B.card=9 →
      ({0,(g : V),b} : Finset V) ⊆ B → Compatible B → Collision B)
    (A : Finset V) (size : A.card=9) (h0 : 0∈A)
    (gen : AddSubgroup.closure (A : Set V) = ⊤)
    (nonunit : ∀ x ∈ A, ∀ y ∈ A, ¬IsUnit (y-x))
    (noThree : ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 420 ≠ 3) : Collision A := by
  have hA := compatible_of_no_three nonunit noThree
  obtain ⟨u,t,g,b,hseed,hsub⟩ := exists_affine_third_seed A h0 gen hA
  exact (collision_affine u t A).mp (checked g b hseed _ (by simpa using size) hsub
    (compatible_affine u t hA))

end NoPivot
end Mod420

#print axioms Mod420.NoPivot.exists_affine_third_seed
#print axioms Mod420.NoPivot.collision_of_ten_triples
