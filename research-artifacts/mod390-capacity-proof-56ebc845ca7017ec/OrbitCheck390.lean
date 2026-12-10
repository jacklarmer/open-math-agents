import Check390Bit
import Capacity390
import NoPivotTransfer

namespace Mod390.OrbitCheck

open Ring390.Bits

set_option exponentiation.threshold 512

private def mask (a : V) : List V → ℕ
  | [] => 1
  | x :: xs => extendMask (mask a xs) (x-a).val

private def clean (a : V) : List V → Bool
  | [] => true
  | x :: xs => decide (x ∉ xs) && clean a xs &&
      decide (mask a xs &&& rot (mask a xs) (x-a).val = 0)

private theorem clean_sound (a : V) (xs : List V) (ok : clean a xs = true) :
    TracksNat (mask a xs) a xs.toFinset ∧ UniqueSums a xs.toFinset := by
  induction xs with
  | nil =>
    refine ⟨tracksNat_empty a, ?_⟩
    intro S T hS hT _
    simp_all
  | cons x xs ih =>
    simp only [clean, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨fresh,prev⟩,disjoint⟩ := ok
    have hx : x ∉ xs.toFinset := by simpa using fresh
    obtain ⟨tracks, unique⟩ := ih prev
    rw [List.toFinset_cons, mask]
    exact ⟨tracksNat_insert tracks hx, (unique_insert_nat_iff tracks hx).mpr ⟨unique,disjoint⟩⟩

def collisionCheck (xs : List V) : Bool :=
  xs.all fun a => clean a (xs.filter fun x => x != a)

theorem no_collision_of_check {xs : List V} (ok : collisionCheck xs = true) :
    ¬ Collision xs.toFinset := by
  obtain checked := List.all_eq_true.mp ok
  rintro ⟨a,ha,S,hS,T,hT,hne,he⟩
  have eq : (xs.filter fun x => x != a).toFinset = xs.toFinset.erase a := by
    ext y
    simp [and_comm]
  have hu := (clean_sound a _ (checked a (List.mem_toFinset.mp ha))).2
  rw [eq] at hu
  exact hne (hu hS hT he)

def GeneratingEight (A : Finset V) : Prop :=
  A.card = 8 ∧ 0 ∈ A ∧ AddSubgroup.closure (A : Set V) = ⊤ ∧
    NoPivot.Compatible A ∧ ¬ Collision A ∧ ¬ OverCapacity A

def properties (xs : List V) : Prop :=
  xs.toFinset.card = 8 ∧ 0 ∈ xs ∧ 2 ∈ xs ∧
    (∃ a ∈ xs, a - (a.val/2) • (2 : V) = 1) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, (b-a).val.gcd 130 ≠ 1) ∧ collisionCheck xs = true

instance propertiesDecidable (xs : List V) : Decidable (properties xs) := by
  unfold properties
  infer_instance

theorem generatingEight_of_properties {xs : List V} (h : properties xs) : GeneratingEight xs.toFinset := by
  obtain ⟨hc,h0,h2,⟨a,ha,ha1⟩,compat,check⟩ := h
  have hn := no_collision_of_check check
  refine ⟨hc, List.mem_toFinset.mpr h0, ?_, ?_, hn, fun ho => hn (collision_of_overCapacity ho)⟩
  · let G := AddSubgroup.closure (xs.toFinset : Set V)
    have two : (2 : V) ∈ G := AddSubgroup.subset_closure (List.mem_toFinset.mpr h2)
    have mem : a ∈ G := AddSubgroup.subset_closure (List.mem_toFinset.mpr ha)
    have one : (1 : V) ∈ G := ha1 ▸ G.sub_mem mem (G.nsmul_mem two (a.val/2))
    apply top_unique
    intro x _
    simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using G.nsmul_mem one x.val
  · exact fun a ha b hb => compat a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)

end Mod390.OrbitCheck

#print axioms Mod390.OrbitCheck.no_collision_of_check
#print axioms Mod390.OrbitCheck.generatingEight_of_properties
