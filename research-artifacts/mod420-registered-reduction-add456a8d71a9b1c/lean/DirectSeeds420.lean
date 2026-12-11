import Affine420
import Capacity420

/-! The gcd-three outsider reduction specializes the modulus-390 affine proof
in DirectSeeds390. Each of the 88 admissible third points lies in the orbit of
one of twenty-two seeds under the stabilizer of the unordered pair {0,3}. -/

namespace Mod420.Direct

def seeds : List ℕ := [5,7,8,10,25,28,35,38,49,52,55,58,65,68,77,80,95,98,119,122,125,128]

def Seed (b : V) : Prop := b.val ∈ seeds

private def outsiderValues : List ℕ :=
  (List.range 420).filter fun z =>
    z % 3 != 0 && z.gcd 420 != 1 && (z + 417).gcd 420 != 1

private def orbitMinimum (z : ℕ) : ℕ :=
  let reflected := (423 - z) % 420
  min (min z ((281*z) % 420)) (min reflected ((281*reflected) % 420))

/-- The 88 admissible outside residues have 22 distinct minimum representatives.
Each of their four-element fibres has been counted in the kernel. -/
theorem outsider_orbit_counts :
    outsiderValues.length = 88 ∧ seeds.length = 22 ∧ seeds.Nodup ∧
    (seeds.all fun b => (outsiderValues.filter fun z => orbitMinimum z == b).length == 4) = true := by
  decide +kernel

theorem seed_ne_fixed {b : V} (h : Seed b) : b ≠ 0 ∧ b ≠ 3 := by
  constructor
  · rintro rfl
    exact (by unfold Seed; decide : ¬ Seed 0) h
  · rintro rfl
    exact (by unfold Seed; decide : ¬ Seed 3) h

private def pivotUnit (i : Fin 2) : Vˣ :=
  match i with
  | 0 => 1
  | 1 => ZMod.unitOfCoprime 281 (by decide)

private theorem pivotUnit_fix (i : Fin 2) : (pivotUnit i : V) * 3 = 3 := by
  fin_cases i <;> decide

/-- The four maps preserving the unordered pair {0,3} cover all
eighty-eight possible third points through twenty-two representatives. -/
private theorem third_orbit : ∀ z : V, z.val%3 ≠ 0 → z.val.gcd 420 ≠ 1 →
    (z-3).val.gcd 420 ≠ 1 → ∃ i : Fin 2, Seed ((pivotUnit i : V)*z) ∨
    Seed ((pivotUnit i : V)*(3-z)) := by
  unfold Seed
  decide +kernel

/-- If all nine points were multiples of three, the 256 subsets at center
zero would have at most 140 distinct sums. -/
theorem mandatory_outsider {A : Finset V} (hc : A.card=9) (h0 : 0∈A) (unique : ¬ Collision A) :
    ∃ z ∈ A, z.val%3 ≠ 0 := by
  classical
  by_contra! none
  apply unique
  apply collision_of_overCapacity
  refine ⟨0,h0,3,by decide,by decide,0,by decide,?_⟩
  let f := ZMod.castHom (by decide : 3 ∣ 420) (ZMod 3)
  have castzero (x : V) : f x = 0 ↔ x.val%3 = 0 := by
    change ZMod.castHom _ (ZMod 3) x = 0 ↔ _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have allsum (S : Finset V) (hS : S ⊆ A.erase 0) : (centeredSum 0 S).val%3=0 := by
    apply (castzero _).mp
    simp only [centeredSum, sub_zero, map_sum]
    exact Finset.sum_eq_zero (fun x hx => (castzero x).mpr (none x (Finset.mem_of_mem_erase (hS hx))))
  have eq : (A.erase 0).powerset.filter (fun S => (centeredSum 0 S).val%3=0) = (A.erase 0).powerset := by
    apply Finset.filter_true_of_mem
    exact fun S hS => allsum S (Finset.mem_powerset.mp hS)
  rw [eq, Finset.card_powerset, Finset.card_erase_of_mem h0, hc]
  decide

theorem nonunit_affine (u : Vˣ) (t : V) {A : Finset V} (hn : NonunitPairs A) :
    NonunitPairs (A.map (affineEquiv u t).toEmbedding) := by
  intro x hx y hy
  obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y',hy',rfl⟩ := Finset.mem_map.mp hy
  change ¬ IsUnit ((u:V)*(y'-t)-(u:V)*(x'-t))
  rw [show (u:V)*(y'-t)-(u:V)*(x'-t) = (u:V)*(y'-x') by ring]
  intro h
  apply hn x' hx' y' hy'
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using (u⁻¹).isUnit.mul h

private theorem gcd_ne_one {x : V} (hn : ¬ IsUnit x) : x.val.gcd 420 ≠ 1 := by
  intro h
  apply hn
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 420).mpr h

/-- A third residue outside the multiples of three can be placed at
one of the twenty-two representatives without losing the first pair. -/
theorem normalize_third {A : Finset V} (h0 : 0∈A) (h3 : 3∈A) (hn : NonunitPairs A)
    {z : V} (hz : z∈A) (hz3 : z.val%3 ≠ 0) :
    ∃ (u : Vˣ) (t b : V), Seed b ∧ 0∈A.map (affineEquiv u t).toEmbedding ∧
      3∈A.map (affineEquiv u t).toEmbedding ∧ b∈A.map (affineEquiv u t).toEmbedding := by
  have hn0 : ¬ IsUnit z := by simpa only [sub_zero] using hn 0 h0 z hz
  obtain ⟨i, hi | hi⟩ := third_orbit z hz3 (gcd_ne_one hn0) (gcd_ne_one (hn 3 h3 z hz))
  · let u := pivotUnit i
    refine ⟨u,0,(u:V)*z,hi,?_,?_,?_⟩
    · exact Finset.mem_map.mpr ⟨0,h0,by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨3,h3,by simpa [affineEquiv,u] using pivotUnit_fix i⟩
    · exact Finset.mem_map.mpr ⟨z,hz,by simp [affineEquiv]⟩
  · let u := pivotUnit i
    refine ⟨-u,3,(u:V)*(3-z),hi,?_,?_,?_⟩
    · exact Finset.mem_map.mpr ⟨3,h3,by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨0,h0,by simpa [affineEquiv,u] using pivotUnit_fix i⟩
    · refine Finset.mem_map.mpr ⟨z,hz,?_⟩
      change (-u : Vˣ).val*(z-3) = (u:V)*(3-z)
      rw [Units.val_neg]
      ring

def TripleCases : Prop := ∀ b : V, Seed b → ∀ A : Finset V, A.card=9 → 0∈A → 3∈A →
  b∈A → NonunitPairs A → Collision A

/-- A gcd-three pair in any nine-set reduces directly to the twenty-two
triple computations, with no class-size or generating-set assumptions. -/
theorem collision_of_twenty_two (checked : TripleCases) {A : Finset V} (hc : A.card=9)
    (hn : NonunitPairs A) {a b : V} (ha : a∈A) (hb : b∈A) (hg : (b-a).val.gcd 420=3) :
    Collision A := by
  classical
  obtain ⟨u, hu⟩ := unit_scale_gcd420 (b-a)
  let B := A.map (affineEquiv u a).toEmbedding
  have h0 : 0 ∈ B := Finset.mem_map.mpr ⟨a,ha,by change (u:V)*(a-a)=0; simp⟩
  have h3 : 3 ∈ B := Finset.mem_map.mpr ⟨b,hb,by
    change (u:V)*(b-a)=3
    simpa only [hg,Nat.cast_ofNat] using hu⟩
  have size : B.card=9 := (Finset.card_map _).trans hc
  have nunit : NonunitPairs B := nonunit_affine u a hn
  apply (collision_affine u a A).mp
  by_contra unique
  obtain ⟨z,hz,hz3⟩ := mandatory_outsider size h0 unique
  obtain ⟨v,t,c,hseed,zero,three,third⟩ := normalize_third h0 h3 nunit hz hz3
  apply unique
  apply (collision_affine v t B).mp
  exact checked c hseed _ ((Finset.card_map _).trans size) zero three third (nonunit_affine v t nunit)

end Mod420.Direct

#print axioms Mod420.Direct.mandatory_outsider
#print axioms Mod420.Direct.normalize_third
#print axioms Mod420.Direct.collision_of_twenty_two
