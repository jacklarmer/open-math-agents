import Check462Bit
import Capacity462

namespace Mod462.Census

open Bits

set_option exponentiation.threshold 512

/-- A successful row carries the support of its distinct centered subset
sums. Each insertion tests the old support against its translate. -/
private def clean (a : V) : List V → Option ℕ
  | [] => some 1
  | x :: xs =>
    match clean a xs with
    | none => none
    | some m =>
      let r := rot m (x-a).val
      if x ∈ xs then none else if m &&& r = 0 then some (m ||| r) else none

private theorem clean_sound (a : V) (xs : List V) {m : ℕ} (ok : clean a xs = some m) :
    TracksNat m a xs.toFinset ∧ UniqueSums a xs.toFinset := by
  induction xs generalizing m with
  | nil =>
    simp only [clean, Option.some.injEq] at ok
    subst m
    refine ⟨tracksNat_empty a, ?_⟩
    intro S T hS hT _
    simp_all
  | cons x xs ih =>
    cases prev : clean a xs with
    | none => simp [clean,prev] at ok
    | some k =>
      obtain ⟨track,unique⟩ := ih prev
      by_cases hx : x ∈ xs
      · simp [clean,prev,hx] at ok
      by_cases sep : k &&& rot k (x-a).val = 0
      · simp only [clean,prev,hx,if_false,sep,if_true,Option.some.injEq] at ok
        subst m
        have fresh : x ∉ xs.toFinset := by simpa using hx
        rw [List.toFinset_cons]
        exact ⟨tracksNat_insert track fresh, (unique_insert_nat_iff track fresh).mpr ⟨unique,sep⟩⟩
      · simp [clean,prev,hx,sep] at ok

def collisionCheck (xs : List V) : Bool :=
  xs.all fun a => (clean a (xs.filter fun x => x != a)).isSome

theorem no_collision_of_check {xs : List V} (ok : collisionCheck xs = true) :
    ¬ Collision xs.toFinset := by
  obtain checked := List.all_eq_true.mp ok
  rintro ⟨a,ha,S,hS,T,hT,hne,he⟩
  have eq : (xs.filter fun x => x != a).toFinset = xs.toFinset.erase a := by
    ext y
    simp [and_comm]
  have atA := checked a (List.mem_toFinset.mp ha)
  cases hmask : clean a (xs.filter fun x => x != a) with
  | none => simp [hmask] at atA
  | some m =>
    have hu := (clean_sound a _ hmask).2
    rw [eq] at hu
    exact hne (hu hS hT he)

/-- These eight-set witnesses generate the ambient group, have only nonunit
pair differences, and stay within capacity for every divisor and residue. -/
def GeneratingEight (A : Finset V) : Prop :=
  A.card = 8 ∧ 0 ∈ A ∧ 2 ∈ A ∧ AddSubgroup.closure (A : Set V) = ⊤ ∧
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) ∧ ¬ Collision A ∧ ¬ OverCapacity A

def properties (xs : List V) : Prop :=
  xs.toFinset.card = 8 ∧ 0 ∈ xs ∧ 2 ∈ xs ∧
    (∃ a ∈ xs, a.val % 2 = 1) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, (b-a).val.gcd 462 ≠ 1) ∧ collisionCheck xs = true

instance propertiesDecidable (xs : List V) : Decidable (properties xs) := by
  unfold properties
  infer_instance

theorem sound {xs : List V} (h : properties xs) : GeneratingEight xs.toFinset := by
  obtain ⟨hc,h0,h2,⟨a,ha,odd⟩,compat,check⟩ := h
  have hn := no_collision_of_check check
  refine ⟨hc,List.mem_toFinset.mpr h0,List.mem_toFinset.mpr h2,?_,?_,hn,
    fun ho => hn (collision_of_overCapacity ho)⟩
  · let G := AddSubgroup.closure (xs.toFinset : Set V)
    have two : (2:V) ∈ G := AddSubgroup.subset_closure (List.mem_toFinset.mpr h2)
    have mem : a ∈ G := AddSubgroup.subset_closure (List.mem_toFinset.mpr ha)
    have split : a.val/2*2 + 1 = a.val := by omega
    have decomp : (a.val/2) • (2:V) + 1 = a := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,nsmul_eq_mul,
        ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n:V)) split
    have eq : a - (a.val/2) • (2:V) = 1 :=
      sub_eq_iff_eq_add.mpr (decomp.symm.trans (add_comm _ _))
    have one : (1:V) ∈ G := eq ▸ G.sub_mem mem (G.nsmul_mem two (a.val/2))
    apply top_unique
    intro x _
    simpa only [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] using G.nsmul_mem one x.val
  · intro x hx y hy u
    apply compat x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
    apply (ZMod.isUnit_iff_coprime (y-x).val 462).mp
    simpa only [ZMod.natCast_zmod_val] using u

end Mod462.Census

#print axioms Mod462.Census.no_collision_of_check
#print axioms Mod462.Census.sound
