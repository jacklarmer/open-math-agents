import Np420CheckDiff

namespace Mod420.ExtensionCover

open Finset Differences

set_option exponentiation.threshold 1024

def signedSupport (a : V) : List V → ℕ
  | [] => 1
  | x :: xs =>
    let m := signedSupport a xs
    m ||| Bits.rot m (x-a).val ||| Bits.rot m (a-x).val

theorem support_correct (a : V) (xs : List V) (hn : xs.Nodup) :
    TracksD (signedSupport a xs) a xs.toFinset := by
  induction xs with
  | nil => exact tracksD_empty a
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simpa only [signedSupport, List.toFinset_cons] using
      tracksD_insert (ih hn.2) (show x ∉ xs.toFinset by simpa using hn.1)

def others (xs : List V) (a : V) := xs.filter (· != a)

theorem others_finset (xs : List V) (a : V) : (others xs a).toFinset = xs.toFinset.erase a := by
  ext y
  simp [others, and_comm]

def row (xs : List V) (a : V) := Bits.rot (signedSupport a (others xs a)) a.val

def BlockedAt (A : Finset V) (a x : V) : Prop :=
  ∃ S ⊆ (insert x A).erase a, ∃ T ⊆ (insert x A).erase a, S ≠ T ∧ centeredSum a S = centeredSum a T

theorem blocked_of_bit (xs : List V) (uniq : xs.Nodup) (a x : V)
    (ha : a ∈ xs) (hx : x ∉ xs) (yes : (row xs a).testBit x.val = true) :
    BlockedAt xs.toFinset a x := by
  have h := support_correct a (others xs a) (uniq.filter _)
  rw [others_finset] at h
  rw [row, testBit_rot _ h.1, h.2] at yes
  obtain ⟨S, hS, T, hT, eq⟩ := yes
  have xin : x ∉ xs.toFinset := by simpa using hx
  have xne : x ≠ a := fun he => hx (he ▸ ha)
  have xT : x ∉ T := fun ht => xin (Finset.mem_of_mem_erase (hT ht))
  have inclusion : xs.toFinset.erase a ⊆ (insert x xs.toFinset).erase a :=
    Finset.erase_subset_erase a (Finset.subset_insert _ _)
  refine ⟨S, hS.trans inclusion, insert x T, Finset.insert_subset ?_ (hT.trans inclusion), ?_, ?_⟩
  · exact Finset.mem_erase.mpr ⟨xne, Finset.mem_insert_self _ _⟩
  · intro same
    exact xin (Finset.mem_of_mem_erase (hS (same ▸ Finset.mem_insert_self x T)))
  · rw [show centeredSum a (insert x T) = (x-a) + centeredSum a T from Finset.sum_insert xT]
    linear_combination eq

abbrev Example := List V × V × V

def valid (r : Example) : Bool :=
  decide r.1.Nodup && r.1.contains r.2.1 && r.1.contains r.2.2 &&
    (row r.1 r.2.1 ||| row r.1 r.2.2 == 2^420-1)

theorem sound {r : Example} (checked : valid r = true) (x : V) (hx : x ∉ r.1) :
    (r.2.1 ∈ r.1 ∧ BlockedAt r.1.toFinset r.2.1 x) ∨
    (r.2.2 ∈ r.1 ∧ BlockedAt r.1.toFinset r.2.2 x) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq] at checked
  obtain ⟨⟨⟨uniq, ha⟩, hb⟩, total⟩ := checked
  have bit : ((row r.1 r.2.1 ||| row r.1 r.2.2).testBit x.val) = true := by
    rw [total]
    exact (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true x.val_lt)
  rw [Nat.testBit_or, Bool.or_eq_true] at bit
  exact bit.elim (fun b => Or.inl ⟨ha, blocked_of_bit _ uniq _ _ ha hx b⟩)
    (fun b => Or.inr ⟨hb, blocked_of_bit _ uniq _ _ hb hx b⟩)

end Mod420.ExtensionCover

#print axioms Mod420.ExtensionCover.sound
