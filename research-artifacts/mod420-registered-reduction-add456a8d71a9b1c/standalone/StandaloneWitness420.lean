import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic
import Mathlib.Data.ZMod.Units

namespace Mod420

abbrev V := ZMod 420

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (B : Finset V) : Prop :=
  ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

def NonunitPairs (A : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)

def InternalUnique (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a, centeredSum a S = centeredSum a T → S = T

theorem internalUnique_iff_noCollision {B : Finset V} : InternalUnique B ↔ ¬ Collision B := by
  constructor
  · rintro h ⟨a, ha, S, hS, T, hT, different, equal⟩
    exact different (h a ha S hS T hT equal)
  · intro h a ha S hS T hT equal
    by_contra different
    exact h ⟨a, ha, S, hS, T, hT, different, equal⟩

end Mod420

namespace Mod420

/-- The conclusion of the registered modulus-420 projection problem. -/
def OverCapacity (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 420 ∧ ∃ r < d,
    420 / d < ((A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)).card

/-- Choosing the full modulus turns the two colliding subsets into a capacity witness. -/
theorem overCapacity_of_collision {A : Finset V} (h : Collision A) : OverCapacity A := by
  obtain ⟨a,ha,S,hS,T,hT,hne,he⟩ := h
  let r := (centeredSum a S).val
  refine ⟨a,ha,420,by decide,dvd_refl _,r,(centeredSum a S).val_lt,?_⟩
  have smem : S ∈ (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 420 = r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
  have tmem : T ∈ (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 420 = r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,he ▸ Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
  exact Finset.one_lt_card.mpr ⟨S,smem,T,tmem,hne⟩

/-- An overflowing residue class, for any divisor, contains two distinct subsets
with equal full centered sum. The quotient and remainder reconstruct its value. -/
theorem collision_of_overCapacity {A : Finset V} (overflow : OverCapacity A) : Collision A := by
  classical
  rcases overflow with ⟨a,ha,d,hd,hdvd,r,_,large⟩
  let P := (A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)
  have less : (Finset.range (420/d)).card < P.card := by simpa only [Finset.card_range] using large
  have onto : Set.MapsTo (fun S => (centeredSum a S).val/d) (↑P) (↑(Finset.range (420/d))) := by
    intro S _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.div_mul_cancel hdvd]
    exact ZMod.val_lt _
  obtain ⟨S,hs,T,ht,hne,quot⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to less onto
  obtain ⟨hS,rs⟩ := Finset.mem_filter.mp hs
  obtain ⟨hT,rt⟩ := Finset.mem_filter.mp ht
  refine ⟨a,ha,S,Finset.mem_powerset.mp hS,T,Finset.mem_powerset.mp hT,hne,ZMod.val_injective 420 ?_⟩
  have mult := congrArg (fun i : ℕ => d*i) quot
  have ds := Nat.div_add_mod (centeredSum a S).val d
  have dt := Nat.div_add_mod (centeredSum a T).val d
  change d*((centeredSum a S).val/d) = d*((centeredSum a T).val/d) at mult
  change (centeredSum a S).val % d = r at rs
  change (centeredSum a T).val % d = r at rt
  omega

end Mod420

#print axioms Mod420.overCapacity_of_collision
#print axioms Mod420.collision_of_overCapacity

namespace Mod420.Witness

/-- An eight-point generating set in the cyclic group of order 420. -/
def points : Finset V := {0,3,5,9,21,45,93,185}

theorem eight_point_witness : points.card = 8 ∧ (0 : V) ∈ points ∧
    AddSubgroup.closure (points : Set V) = ⊤ ∧ NonunitPairs points ∧
    ¬ OverCapacity points := by
  have counts : ∀ a ∈ points, ((points.erase a).powerset.image (centeredSum a)).card =
      (points.erase a).powerset.card := by decide +kernel
  have bad : ∀ a ∈ points, ∀ b ∈ points, ¬ (b-a).val.Coprime 420 := by decide +kernel
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · let G := AddSubgroup.closure (points : Set V)
    have three : (3 : V) ∈ G := AddSubgroup.subset_closure (show (3 : V) ∈ points by decide)
    have five : (5 : V) ∈ G := AddSubgroup.subset_closure (show (5 : V) ∈ points by decide)
    have one : (1 : V) ∈ G := by
      have h := G.sub_mem (G.add_mem three three) five
      rwa [show (3 : V) + 3 - 5 = 1 by decide] at h
    apply top_unique
    intro x _
    simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using G.nsmul_mem one x.val
  · intro a ha b hb unit
    apply bad a ha b hb
    apply (ZMod.isUnit_iff_coprime (b-a).val 420).mp
    simpa only [ZMod.natCast_zmod_val] using unit
  · intro overflow
    obtain ⟨a,ha,S,hs,T,ht,distinct,equal⟩ := collision_of_overCapacity overflow
    exact distinct ((Finset.card_image_iff.mp (counts a ha)) (Finset.mem_powerset.mpr hs)
      (Finset.mem_powerset.mpr ht) equal)

end Mod420.Witness

#print axioms Mod420.Witness.eight_point_witness
