import Base462
import Witness154

/- The quotient embedding and the same- and mixed-class transfer specialize the
modulus-390 proofs by jacklarmer. The capacity reduction is by holoiii, PR 141109. -/

namespace Mod154.Differences
def Difference (a : V) (X : Finset V) (z : V) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, centeredSum a S - centeredSum a T = z
end Mod154.Differences

namespace Mod462
/-- Identifies the quotient coordinates with the multiples of 3. -/
def triple : Mod154.V →+ V where
  toFun x := ((3*x.val : ℕ) : V)
  map_zero' := by simp
  map_add' x y := by
    change ((3*(x+y).val : ℕ) : V) = ((3*x.val : ℕ) : V) + ((3*y.val : ℕ) : V)
    rw [← Nat.cast_add, ← Nat.mul_add, ZMod.val_add]
    apply ZMod.val_injective 462
    have mod3 (n : ℕ) : (3*n)%462 = 3*(n%154) := Nat.mul_mod_mul_left 3 n 154
    simp only [ZMod.val_natCast, mod3, Nat.mod_mod]

private theorem triple_val (x : Mod154.V) : (triple x).val = 3*x.val := by
  change (((3*x.val : ℕ) : V)).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := x.val_lt; omega)]

def coset (c : Fin 3) : Mod154.V ↪ V where
  toFun x := triple x + (c.val : V)
  inj' := by
    intro x y h
    have eq := congrArg ZMod.val (add_right_cancel h)
    rw [triple_val, triple_val] at eq
    apply ZMod.val_injective 154
    omega

theorem coset_val (c : Fin 3) (x : Mod154.V) : ((coset c) x).val = 3*x.val+c.val := by
  change (triple x+(c.val : V)).val = _
  rw [ZMod.val_add, triple_val, ZMod.val_natCast, Nat.mod_eq_of_lt (show c.val < 462 by omega),
    Nat.mod_eq_of_lt (by have := x.val_lt; omega)]

theorem coset_range (c : Fin 3) (y : V) : (∃ x, coset c x = y) ↔ y.val%3 = c.val := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [coset_val]
    omega
  · intro hy
    refine ⟨((y.val/3 : ℕ) : Mod154.V), ZMod.val_injective 462 ?_⟩
    rw [coset_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := y.val_lt; omega)]
    omega

theorem centered_coset (c : Fin 3) (a : Mod154.V) (S : Finset Mod154.V) :
    centeredSum (coset c a) (S.map (coset c)) = triple (Mod154.centeredSum a S) := by
  simp only [centeredSum, Mod154.centeredSum, Finset.sum_map, map_sum, map_sub]
  apply Finset.sum_congr rfl
  intro x _
  change (triple x + c.val) - (triple a + c.val) = triple x - triple a
  abel

private theorem zero_map_sub {A : Finset V} {B S : Finset Mod154.V} {a : Mod154.V}
    (hB : ∀ x ∈ B, coset 0 x ∈ A) (hS : S ⊆ B.erase a) :
    S.map (coset 0) ⊆ A.erase (coset 0 a) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hn, hxB⟩ := Finset.mem_erase.mp (hS hx)
  exact Finset.mem_erase.mpr ⟨fun e => hn ((coset 0).injective e), hB x hxB⟩

/-- A collision-free nine-set with exactly two outsiders has seven internally
unique mod-154 coordinates in the zero class. The normalized pair 0,3 maps to 0,1. -/
theorem seven_zero_part {A : Finset V} (hc : A.card = 9) (h0 : 0 ∈ A) (h3 : 3 ∈ A)
    (hfree : ¬ Collision A) (htwo : (A.filter fun y => y.val%3 ≠ 0).card = 2) :
    ∃ B : Finset Mod154.V, B.card = 7 ∧ 0 ∈ B ∧ 1 ∈ B ∧ Mod154.InternalUnique B ∧
      ∀ x ∈ B, coset 0 x ∈ A := by
  classical
  let B := Finset.univ.filter fun x : Mod154.V => coset 0 x ∈ A
  have m (x : Mod154.V) : x ∈ B ↔ coset 0 x ∈ A := by simp [B]
  have sub (x : Mod154.V) (hx : x ∈ B) := (m x).mp hx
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
  rw [← image_eq, Finset.card_map, htwo, hc] at count
  refine ⟨B, by omega, (m 0).mpr (by exact h0), (m 1).mpr (by exact h3), ?_, sub⟩
  intro a ha S hS T hT hsum
  by_contra hne
  apply hfree
  refine ⟨coset 0 a, sub a ha, S.map (coset 0), zero_map_sub sub hS,
    T.map (coset 0), zero_map_sub sub hT, fun h => hne (Finset.map_inj.mp h), ?_⟩
  rw [centered_coset, centered_coset, hsum]

private theorem nonzero_coset_separate {c : Fin 3} (hc : c ≠ 0) (x y : Mod154.V) :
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
theorem same_class_missing {A : Finset V} {B : Finset Mod154.V} (hfree : ¬ Collision A)
    (hB : ∀ x ∈ B, coset 0 x ∈ A) {c : Fin 3} (hc : c ≠ 0)
    {u v : Mod154.V} (hu : coset c u ∈ A) (hv : coset c v ∈ A) (hne : u ≠ v) :
    ∀ a ∈ B, ¬ Mod154.Differences.Difference a (B.erase a) (v-u) := by
  rintro a ha ⟨S,hS,T,hT,hDiff⟩
  have notmap (x : Mod154.V) (U : Finset Mod154.V) : coset c x ∉ U.map (coset 0) := by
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

theorem outside_zero_coset {u : V} (h : u.val % 3 ≠ 0) (b : Mod154.V) : u ≠ coset 0 b := by
  intro e
  exact h ((coset_range 0 u).mp ⟨b,e.symm⟩)

theorem outside_zero_map {u : V} (h : u.val % 3 ≠ 0) (S : Finset Mod154.V) :
    u ∉ S.map (coset 0) := by
  intro hu
  obtain ⟨b,_,e⟩ := Finset.mem_map.mp hu
  exact outside_zero_coset h b e.symm

theorem zero_subset_map {A : Finset V} {B : Finset Mod154.V}
    (hB : ∀ x ∈ B, coset 0 x ∈ A) {a : Mod154.V} {S : Finset Mod154.V} (hS : S ⊆ B.erase a) :
    S.map (coset 0) ⊆ A.erase (coset 0 a) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hn,hxB⟩ := Finset.mem_erase.mp (hS hx)
  exact Finset.mem_erase.mpr ⟨fun e => hn ((coset 0).injective e), hB _ hxB⟩

theorem mixed_outsider_collision {A : Finset V} {B : Finset Mod154.V}
    (hB : ∀ x ∈ B, coset 0 x ∈ A) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (h1 : u.val % 3 = 1) (h2 : v.val % 3 = 2)
    (cover : ∀ s : Mod154.V, ∃ a ∈ B, Mod154.Differences.Difference a (B.erase a) (s-2*a)) : Collision A := by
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
  have zeroapply (b : Mod154.V) : coset 0 b = triple b := by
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

/-- The two finite signed-difference properties required only of the
internally unique seven-sets containing the coordinates zero and one. -/
def SevenCoverage : Prop := ∀ B : Finset Mod154.V, B.card = 7 → 0 ∈ B → 1 ∈ B →
  Mod154.InternalUnique B →
  (∀ s : Mod154.V, ∃ a ∈ B, Mod154.Differences.Difference a (B.erase a) s) ∧
  (∀ s : Mod154.V, ∃ a ∈ B, Mod154.Differences.Difference a (B.erase a) (s-2*a))

theorem two_outside_of_seven_coverage (coverage : SevenCoverage) {A : Finset V}
    (hc : A.card = 9) (h0 : 0 ∈ A) (h3 : 3 ∈ A)
    (htwo : (A.filter fun y => y.val%3 ≠ 0).card = 2) : Collision A := by
  by_contra hfree
  obtain ⟨B,hB,hz,ho,hUnique,embedded⟩ := seven_zero_part hc h0 h3 hfree htwo
  obtain ⟨same,mixed⟩ := coverage B hB hz ho hUnique
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (A.filter fun y => y.val%3 ≠ 0).card by omega)
  obtain ⟨huA,hu3⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvA,hv3⟩ := Finset.mem_filter.mp hv
  by_cases equalClass : u.val%3 = v.val%3
  · let c : Fin 3 := ⟨u.val%3, Nat.mod_lt _ (by decide)⟩
    have cn : c ≠ 0 := by intro h; exact hu3 (congrArg Fin.val h)
    obtain ⟨x,hx⟩ := (coset_range c u).mpr rfl
    obtain ⟨y,hy⟩ := (coset_range c v).mpr equalClass.symm
    have hxy : x ≠ y := by intro eq; apply ne; rw [←hx, ←hy, eq]
    obtain ⟨a,ha,hit⟩ := same (y-x)
    exact same_class_missing hfree embedded cn (hx ▸ huA) (hy ▸ hvA) hxy a ha hit
  · by_cases one : u.val%3 = 1
    · exact hfree (mixed_outsider_collision embedded huA hvA one (by omega) mixed)
    · exact hfree (mixed_outsider_collision embedded hvA huA (by omega) (by omega) mixed)

end Mod462

#print axioms Mod462.two_outside_of_seven_coverage
