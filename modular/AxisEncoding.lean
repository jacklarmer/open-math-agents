import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Card

namespace Mod330.AxisProfiles

abbrev R := ZMod 110

def entries : List (ℕ × R) :=
  [(1,0), (2,5), (4,11), (8,15), (16,25), (32,33), (64,35), (128,45),
   (256,55), (512,65), (1024,75), (2048,77), (4096,85), (8192,95),
   (16384,99), (32768,105)]

def decode (mask : ℕ) : Finset R :=
  ((entries.filter fun p => (mask &&& p.1) == p.1).map Prod.snd).toFinset

def pool : List ℕ := (entries.drop 2).map Prod.fst

def profile (l : List ℕ) : ℕ := l.foldr (· ||| ·) 3

private theorem mem_decode {m : ℕ} {x : R} :
    x ∈ decode m ↔ ∃ p ∈ entries, (m &&& p.1) = p.1 ∧ p.2 = x := by
  simp only [decode, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  grind

theorem decode_mono {m s : ℕ} (h : (m &&& s) = s) : decode s ⊆ decode m := by
  intro x hx
  obtain ⟨p,hp,hb,rfl⟩ := mem_decode.mp hx
  apply mem_decode.mpr
  refine ⟨p,hp,?_,rfl⟩
  calc m &&& p.1 = m &&& (s &&& p.1) := by rw [hb]
       _ = p.1 := by rw [← Nat.land_assoc,h,hb]

private theorem single_bit (m n i : ℕ) :
    ((m ||| n) &&& 2^i) = 2^i ↔ (m &&& 2^i) = 2^i ∨ (n &&& 2^i) = 2^i := by
  simp only [Nat.and_two_pow, Nat.testBit_or]
  cases m.testBit i <;> cases n.testBit i <;> simp

private theorem decode_union (m n : ℕ) : decode (m ||| n) = decode m ∪ decode n := by
  have powers : entries.all (fun p => p.1 == 2 ^ p.1.log2) = true := by decide
  ext x
  simp only [Finset.mem_union, mem_decode]
  constructor
  · rintro ⟨p, hp, hb, rfl⟩
    have eqp := beq_iff_eq.mp (List.all_eq_true.mp powers p hp)
    have sep : ((m ||| n) &&& p.1) = p.1 ↔ (m &&& p.1) = p.1 ∨ (n &&& p.1) = p.1 := by
      conv => lhs; rw [eqp]
      conv => rhs; rw [eqp]
      exact single_bit _ _ _
    rcases sep.mp hb with h | h
    · exact Or.inl ⟨p,hp,h,rfl⟩
    · exact Or.inr ⟨p,hp,h,rfl⟩
  · rintro (⟨p,hp,hb,rfl⟩ | ⟨p,hp,hb,rfl⟩)
    all_goals
      refine ⟨p, hp, ?_, rfl⟩
      have eqp := beq_iff_eq.mp (List.all_eq_true.mp powers p hp)
      rw [eqp] at hb ⊢
      exact (single_bit _ _ _).mpr (by first | exact Or.inl hb | exact Or.inr hb)

private theorem profile_subset {A : Finset R} (h0 : (0:R) ∈ A) (h5 : (5:R) ∈ A)
    (l : List (ℕ × R)) (hv : ∀ p ∈ l, p ∈ entries ∧ p.2 ∈ A) :
    decode (profile (l.map Prod.fst)) ⊆ A := by
  have single : entries.all (fun p => decide (decode p.1 = {p.2})) = true := by decide
  induction l with
  | nil =>
    have h : decode (profile []) = {(0:R), 5} := by decide
    change decode (profile []) ⊆ A
    rw [h]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h5)
  | cons p ps ih =>
    change decode (p.1 ||| profile (ps.map Prod.fst)) ⊆ A
    rw [decode_union, of_decide_eq_true (List.all_eq_true.mp single p (hv p (by simp)).1)]
    exact Finset.union_subset (Finset.singleton_subset_iff.mpr (hv p (by simp)).2)
      (ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)))

theorem exists_profile {A : Finset R} (hsub : A ⊆ (entries.map Prod.snd).toFinset)
    (h0 : 0 ∈ A) (h5 : 5 ∈ A) (hc : A.card = 9) :
    ∃ l ∈ pool.sublistsLen 7, decode (profile l) ⊆ A := by
  let t := entries.drop 2
  let keep := t.filter (fun p => decide (p.2 ∈ A))
  have below : keep.Sublist t := List.filter_sublist
  have rest : entries = (1,0) :: (2,5) :: t := rfl
  have exclude : (0:R) ∉ t.map Prod.snd ∧ (5:R) ∉ t.map Prod.snd := by decide
  have nodup : (t.map Prod.snd).Nodup := by decide
  have same : (keep.map Prod.snd).toFinset = (A.erase 0).erase 5 := by
    ext x
    simp only [keep, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Finset.mem_erase]
    constructor
    · rintro ⟨p, ⟨hp,hx⟩, rfl⟩
      have hm : p.2 ∈ t.map Prod.snd := List.mem_map.mpr ⟨p,hp,rfl⟩
      exact ⟨fun he => exclude.2 (he ▸ hm), fun he => exclude.1 (he ▸ hm), hx⟩
    · rintro ⟨h5',h0',hx⟩
      have hm := hsub hx
      rw [rest] at hm
      simp only [List.map_cons, List.mem_toFinset, List.mem_cons] at hm
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ((hm.resolve_left h0').resolve_left h5')
      exact ⟨p,⟨hp,hx⟩,rfl⟩
  have len := List.toFinset_card_of_nodup ((below.map Prod.snd).nodup nodup)
  rw [same, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide,h5⟩),
    Finset.card_erase_of_mem h0, hc] at len
  refine ⟨keep.map Prod.fst, List.mem_sublistsLen.mpr ⟨below.map _, by simpa using len.symm⟩,
    profile_subset h0 h5 keep ?_⟩
  intro p hp
  obtain ⟨hm, ha⟩ := List.mem_filter.mp hp
  exact ⟨by rw [rest]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm),
    of_decide_eq_true ha⟩

end Mod330.AxisProfiles
