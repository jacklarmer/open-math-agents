import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

-- Source: mod390-four-kernel/Check390.lean
section
namespace Ring390.Check

abbrev Row := Nat × Nat

def full : Nat := 2^390 - 1
def rot (m d : Nat) : Nat := ((m <<< d) &&& full) ||| (m >>> (390-d))
def gap (a b : Nat) : Nat := (a+390-b)%390
def extend (m a b : Nat) : Nat := m ||| rot m (gap b a) ||| rot m (gap a b)

/-- Construct the signed-difference row at the proposed new center, checking
for an internal centered collision as each old point is inserted. -/
def fresh (b : Nat) : Nat → List Row → Option Nat
  | m, [] => some m
  | m, (a,_)::rs =>
    if m.testBit (gap a b) then none else fresh b (extend m b a) rs

def next (rs : List Row) (b : Nat) : Option (List Row) := do
  let m ← fresh b 1 rs
  return (b,m) :: rs.map (fun (a,s) => (a,extend s a b))

def forbidden (rs : List Row) := rs.foldl (fun m r => m ||| rot r.2 r.1) 0

def after (p b : Nat) (rs : List Row) : Nat :=
  p &&& (full ^^^ ((2^(b+1)-1) ||| forbidden rs))

def members : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p =>
    if p = 0 then [] else
    let i := p.log2
    i :: members n (p % 2^i)

def covered : Nat → List Row → Nat → Bool
  | 0, _, _ => false
  | n+1, rs, pool =>
    (members 390 pool).all (fun b =>
      match next rs b with
      | none => true
      | some t => covered n t (after pool b t))

def base (g : Nat) : List Row := [(0,extend 1 0 g),(g,extend 1 g 0)]
def initialPool (g : Nat) : Nat := full ^^^ forbidden (base g)
def verify (g : Nat) : Bool := covered 5 (base g) (initialPool g)

end Ring390.Check
end

-- Source: mod390-four-kernel/Mod390Common.lean
section
namespace Ring390

abbrev V := ZMod 390

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (B : Finset V) : Prop :=
  ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

def InternalUnique (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a,
    centeredSum a S = centeredSum a T → S = T

end Ring390
end

-- Source: mod390-four-kernel/Check390Bit.lean
section
/- Adapted from the modulo-110 proof in jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

namespace Ring390.Bits

open Finset


/-- One bit for every centered subset sum of the current points. -/
def Tracks (m : BitVec 390) (a : V) (X : Finset V) : Prop :=
  ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

def UniqueSums (a : V) (X : Finset V) : Prop :=
  ∀ ⦃S T : Finset V⦄, S ⊆ X → T ⊆ X → centeredSum a S = centeredSum a T → S = T

theorem rotate_at (m : BitVec 390) (d z : V) :
    (m.rotateLeft d.val).getLsbD z.val = m.getLsbD (z - d).val := by
  rw [BitVec.getLsbD_rotateLeft_of_le d.val_lt]
  by_cases h : z.val < d.val
  · have hd : d ≠ 0 := by intro hd; simp [hd] at h
    let _ : NeZero d := ⟨hd⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
    have hz := z.val_lt
    have hd' := d.val_lt
    simp [h, Nat.add_comm, Nat.mod_eq_of_lt (show 390 - d.val + z.val < 390 by omega)]
  · simp [h, z.val_lt, ZMod.val_sub (le_of_not_gt h)]

private theorem split_subset {X S : Finset V} {x : V} (hS : S ⊆ insert x X) :
    S ⊆ X ∨ ∃ T ⊆ X, S = insert x T := by
  have h := mem_powerset.mpr hS
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨T, ht, hT⟩
  · exact Or.inl (mem_powerset.mp h)
  · exact Or.inr ⟨T, mem_powerset.mp ht, hT.symm⟩

private theorem centered_insert {a x : V} {S X : Finset V} (hx : x ∉ X) (hS : S ⊆ X) :
    centeredSum a (insert x S) = (x-a) + centeredSum a S := by
  have hxS : x ∉ S := fun h => hx (hS h)
  exact sum_insert hxS

theorem tracks_empty (a : V) : Tracks (1#390) a ∅ := by
  intro z
  simp [centeredSum]
  exact eq_comm

theorem tracks_insert {m : BitVec 390} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    Tracks (m ||| m.rotateLeft (x-a).val) a (insert x X) := by
  intro z
  rw [BitVec.getLsbD_or, Bool.or_eq_true, rotate_at, hm, hm]
  constructor
  · rintro (⟨S, hS, hs⟩ | ⟨S, hS, hs⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), hs⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, ?_⟩
      rw [centered_insert hx hS, hs]
      abel
  · rintro ⟨S, hS, hs⟩
    rcases split_subset hS with hin | ⟨T, hT, rfl⟩
    · exact Or.inl ⟨S, hin, hs⟩
    · rw [centered_insert hx hT] at hs
      exact Or.inr ⟨T, hT, by rw [← hs]; abel⟩

private theorem and_eq_zero_iff (m n : BitVec 390) :
    m &&& n = 0 ↔ ∀ z : V, ¬(m.getLsbD z.val = true ∧ n.getLsbD z.val = true) := by
  constructor
  · rintro he z ⟨hm, hn⟩
    have h := congrArg (fun v : BitVec 390 => v.getLsbD z.val) he
    simp [hm, hn] at h
  · intro h
    refine BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => ?_
    have hr := h (i : V)
    rw [ZMod.val_natCast_of_lt hi] at hr
    simp_all

theorem unique_insert_iff {m : BitVec 390} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔
      UniqueSums a X ∧ m &&& m.rotateLeft (x-a).val = 0 := by
  rw [and_eq_zero_iff]
  have hmask : ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z := hm
  simp only [rotate_at, hmask]
  constructor
  · intro hi
    refine ⟨fun _ _ hS hT => hi (hS.trans (subset_insert _ _))
      (hT.trans (subset_insert _ _)), ?_⟩
    rintro z ⟨⟨S, hS, hs⟩, ⟨T, hT, ht⟩⟩
    have he : centeredSum a S = centeredSum a (insert x T) := by
      rw [centered_insert hx hT, hs, ht]; abel
    have eqs := hi (hS.trans (subset_insert _ _)) (insert_subset_insert x hT) he
    exact hx (hS (eqs ▸ mem_insert_self x T))
  · rintro ⟨hi, hdis⟩ S T hS hT he
    have cross {P Q : Finset V} (hP : P ⊆ X) (hQ : Q ⊆ X)
        (eqs : centeredSum a P = centeredSum a (insert x Q)) : False := by
      apply hdis (centeredSum a P)
      refine ⟨⟨P, hP, rfl⟩, ⟨Q, hQ, ?_⟩⟩
      rw [eqs, centered_insert hx hQ]; abel
    rcases split_subset hS with hs | ⟨P, hP, rfl⟩ <;>
      rcases split_subset hT with ht | ⟨Q, hQ, rfl⟩
    · exact hi hs ht he
    · exact (cross hs hQ he).elim
    · exact (cross ht hP he.symm).elim
    · rw [centered_insert hx hP, centered_insert hx hQ] at he
      rw [hi hP hQ (add_left_cancel he)]

/-- Rotation and support update used by the integer-mask search. -/
def rot (s d : ℕ) : ℕ := ((s <<< d) &&& (2^390 - 1)) ||| (s >>> (390-d))

def extendMask (s d : ℕ) : ℕ := s ||| rot s d

def TracksNat (s : ℕ) (a : V) (X : Finset V) : Prop :=
  s < 2^390 ∧ ∀ z : V, s.testBit z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

private theorem tracks_toNat_iff (m : BitVec 390) (a : V) (X : Finset V) :
    TracksNat m.toNat a X ↔ Tracks m a X :=
  ⟨fun h => h.2, fun h => ⟨m.isLt, h⟩⟩

theorem rot_toNat (m : BitVec 390) (d : ℕ) (hd : d < 390) :
    rot m.toNat d = (m.rotateLeft d).toNat := by
  simp only [rot, BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hd, Nat.and_two_pow_sub_one_eq_mod]

theorem tracksNat_empty (a : V) : TracksNat 1 a ∅ :=
  (tracks_toNat_iff (1#390) a ∅).mpr (tracks_empty a)

theorem tracksNat_insert {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    TracksNat (extendMask s (x-a).val) a (insert x X) := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  have hu := (tracks_toNat_iff _ _ _).mpr (tracks_insert hm hx)
  simpa only [BitVec.toNat_or, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT,
    extendMask] using hu

theorem unique_insert_nat_iff {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔ UniqueSums a X ∧ s &&& rot s (x-a).val = 0 := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  rw [unique_insert_iff hm hx]
  apply and_congr_right
  intro _
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT]
  rfl

theorem unique_of_no_collision {A X : Finset V} {a : V}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : X ⊆ A.erase a) : UniqueSums a X := by
  intro S T hS hT he
  by_contra hne
  exact hn ⟨a, ha, S, hS.trans hX, T, hT.trans hX, hne, he⟩

theorem no_overlap_of_no_collision {A X : Finset V} {a x : V} {s : ℕ}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : insert x X ⊆ A.erase a)
    (hs : TracksNat s a X) (hx : x ∉ X) : s &&& rot s (x-a).val = 0 :=
  ((unique_insert_nat_iff hs hx).mp (unique_of_no_collision hn ha hX)).2


end Ring390.Bits
end

-- Source: mod390-four-kernel/Check390Diff.lean
section
/- Adapted from the modulo-110 proof in jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

namespace Ring390.Differences

open Finset Bits


def Difference (a : V) (X : Finset V) (z : V) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, centeredSum a S - centeredSum a T = z

def TracksD (m : ℕ) (a : V) (X : Finset V) : Prop :=
  m < 2^390 ∧ ∀ z : V, m.testBit z.val = true ↔ Difference a X z

theorem testBit_rot (m : ℕ) (hm : m < 2^390) (d z : V) :
    (rot m d.val).testBit z.val = m.testBit (z-d).val := by
  let v := BitVec.ofNatLT m hm
  change (rot v.toNat d.val).testBit z.val = v.getLsbD (z-d).val
  rw [rot_toNat v d.val d.val_lt]
  exact rotate_at v d z

theorem rot_lt (m : ℕ) (hm : m < 2^390) (d : V) : rot m d.val < 2^390 := by
  let v := BitVec.ofNatLT m hm
  change rot v.toNat d.val < 2^390
  rw [rot_toNat v d.val d.val_lt]
  exact BitVec.isLt _

private theorem from_insert {a x : V} {X S : Finset V} (hx : x ∉ X)
    (hs : S ⊆ insert x X) : ∃ U ⊆ X,
      centeredSum a S = centeredSum a U ∨ centeredSum a S = (x-a) + centeredSum a U := by
  have h := mem_powerset.mpr hs
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨U, hu, rfl⟩
  · exact ⟨S, mem_powerset.mp h, Or.inl rfl⟩
  · have sub := mem_powerset.mp hu
    exact ⟨U, sub, Or.inr (sum_insert (fun h => hx (sub h)))⟩

theorem difference_insert {a x z : V} {X : Finset V} (hx : x ∉ X) :
    Difference a (insert x X) z ↔
      (Difference a X z ∨ Difference a X (z-(x-a))) ∨ Difference a X (z-(a-x)) := by
  constructor
  · rintro ⟨S, hS, T, hT, he⟩
    obtain ⟨U, hU, hsu⟩ := from_insert (a := a) hx hS
    obtain ⟨W, hW, htw⟩ := from_insert (a := a) hx hT
    rcases hsu with hs | hs <;> rcases htw with ht | ht
    · exact Or.inl (Or.inl ⟨U, hU, W, hW, by rw [← he, hs, ht]⟩)
    · exact Or.inr ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩
    · exact Or.inl (Or.inr ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩)
    · exact Or.inl (Or.inl ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩)
  · have hi (S : Finset V) (hS : S ⊆ X) :
        centeredSum a (insert x S) = (x-a) + centeredSum a S :=
      sum_insert (fun h => hx (hS h))
    rintro ((⟨S, hS, T, hT, he⟩ | ⟨S, hS, T, hT, he⟩) | ⟨S, hS, T, hT, he⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
      rw [hi S hS]
      linear_combination he
    · refine ⟨S, hS.trans (subset_insert _ _), insert x T, insert_subset_insert _ hT, ?_⟩
      rw [hi T hT]
      linear_combination he

theorem tracksD_empty (a : V) : TracksD 1 a ∅ := by
  refine ⟨by decide, ?_⟩
  intro z
  simpa [Difference, centeredSum] using (tracksNat_empty a).2 z

theorem tracksD_insert {m : ℕ} {a x : V} {X : Finset V}
    (hm : TracksD m a X) (hx : x ∉ X) :
    TracksD (m ||| rot m (x-a).val ||| rot m (a-x).val) a (insert x X) := by
  refine ⟨Nat.or_lt_two_pow (Nat.or_lt_two_pow hm.1 (rot_lt m hm.1 _)) (rot_lt m hm.1 _), ?_⟩
  intro z
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_rot _ hm.1, hm.2]
  exact (difference_insert hx).symm

theorem differenceBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    m.testBit (b-a).val = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨S, hS, T, hT, he⟩ := (hm.2 _).mp h
  have eqs : centeredSum a S = centeredSum a (insert b T) := by
    have hi : centeredSum a (insert b T) = (b-a) + centeredSum a T :=
      sum_insert (fun h => hb (hT h))
    rw [hi]
    linear_combination he
  have sets := unique_of_no_collision hn ha hX
    (hS.trans (subset_insert _ _)) (insert_subset_insert _ hT) eqs
  exact hb (hS (sets ▸ mem_insert_self b T))

/-- Test the globally indexed candidate bit removed by the rotated difference mask. -/
theorem candidateBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    (rot m a.val).testBit b.val = false := by
  rw [testBit_rot m hm.1]
  exact differenceBit_false hn ha hX hm hb


end Ring390.Differences
end

-- Source: mod390-four-kernel/Check390Basic.lean
section
namespace Ring390

theorem internalUnique_iff_noCollision {B : Finset V} :
    InternalUnique B ↔ ¬ Collision B := by
  constructor
  · rintro h ⟨a, ha, S, hS, T, hT, hne, heq⟩
    exact hne (h a ha S hS T hT heq)
  · intro h a ha S hS T hT heq
    by_contra hne
    exact h ⟨a, ha, S, hS, T, hT, hne, heq⟩

end Ring390
end

-- Source: mod390-four-kernel/Check390Rows.lean
section
/- Adapted from the modulo-110 proof in jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

namespace Ring390.Rows

open Finset Differences

def points (rs : List Check.Row) : Finset V :=
  (rs.map (fun r => (r.1 : V))).toFinset

def OK (rs : List Check.Row) : Prop :=
  (rs.map (fun r => (r.1 : V))).Nodup ∧
    ∀ r ∈ rs, r.1 < 390 ∧ TracksD r.2 (r.1 : V) ((points rs).erase (r.1 : V))

theorem row_mem {rs : List Check.Row} {r : Check.Row} (hr : r ∈ rs) :
    (r.1 : V) ∈ points rs :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem gap_val (x a : V) : Check.gap x.val a.val = (x-a).val := by
  have bound : a.val ≤ x.val + 390 := by have := a.val_lt; omega
  have h : ((x.val + 390 - a.val : ℕ) : V) = x-a := by
    rw [Nat.cast_sub bound, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [show ((390 : ℕ) : V) = 0 by decide, add_zero]
  rw [← h, ZMod.val_natCast]
  rfl

private theorem extend_sound {m : ℕ} {a x : V} {X : Finset V}
    (hs : TracksD m a X) (hx : x ∉ X) :
    TracksD (Check.extend m a.val x.val) a (insert x X) := by
  rw [Check.extend, gap_val, gap_val]
  exact tracksD_insert hs hx

private theorem fresh_sound {B : Finset V} {b : V} (hn : ¬ Collision B)
    (hb : b ∈ B) (rs : List Check.Row) {X : Finset V} {m : ℕ}
    (hm : TracksD m b X) (hX : X ⊆ B.erase b)
    (hnodup : (rs.map (fun r => (r.1 : V))).Nodup)
    (hr : ∀ r ∈ rs, r.1 < 390 ∧ (r.1 : V) ∈ B.erase b ∧ (r.1 : V) ∉ X) :
    ∃ k, Check.fresh b.val m rs = some k ∧ TracksD k b (X ∪ points rs) := by
  induction rs generalizing X m with
  | nil => exact ⟨m, rfl, by simpa [points] using hm⟩
  | cons r rs ih =>
    have hh := hr r (by simp)
    have hval : (r.1 : V).val = r.1 := ZMod.val_natCast_of_lt hh.1
    have hd := List.nodup_cons.mp hnodup
    have hin := insert_subset hh.2.1 hX
    have hbit := differenceBit_false hn hb hin hm hh.2.2
    have hext := extend_sound hm hh.2.2
    rw [← gap_val, hval] at hbit
    rw [hval] at hext
    obtain ⟨k, hk, htrack⟩ := ih hext hin hd.2 (by
      intro t ht
      have h := hr t (by simp [ht])
      refine ⟨h.1, h.2.1, ?_⟩
      simp only [mem_insert, not_or]
      exact ⟨fun e => hd.1 (List.mem_map.mpr ⟨t, ht, e⟩), h.2.2⟩)
    refine ⟨k, by simpa only [Check.fresh, hbit, Bool.false_eq_true, if_false] using hk, ?_⟩
    have heq : X ∪ points (r :: rs) = insert (r.1 : V) X ∪ points rs := by
      ext z
      simp [points, or_left_comm]
    rwa [heq]

/-- The implementation of a successful step tracks exactly the differences of the
enlarged point set. Internal uniqueness of the ambient set ensures success. -/
theorem next_sound {B : Finset V} {rs : List Check.Row} {b : V}
    (hU : Ring390.InternalUnique B) (hr : OK rs) (hsub : points rs ⊆ B)
    (hb : b ∈ B) (hf : b ∉ points rs) :
    ∃ ts, Check.next rs b.val = some ts ∧ OK ts ∧ points ts = insert b (points rs) := by
  have hn := internalUnique_iff_noCollision.mp hU
  obtain ⟨m, hm, ht⟩ := fresh_sound hn hb rs (tracksD_empty b)
    (empty_subset _) hr.1 (by
      intro r hrmem
      have ha := row_mem hrmem
      exact ⟨(hr.2 r hrmem).1, mem_erase.mpr ⟨fun e => hf (e ▸ ha), hsub ha⟩, notMem_empty _⟩)
  rw [empty_union] at ht
  let update (r : Check.Row) : Check.Row := (r.1, Check.extend r.2 r.1 b.val)
  let ts : List Check.Row := (b.val, m) :: rs.map update
  have hmap : ts.map (fun r => (r.1 : V)) = b :: rs.map (fun r => (r.1 : V)) := by
    simp [ts, update, List.map_map, Function.comp_def]
  have hpts : points ts = insert b (points rs) := by
    simp only [points, hmap, List.toFinset_cons]
  refine ⟨ts, ?_, ⟨?_, ?_⟩, hpts⟩
  · simp only [Check.next, hm]
    rfl
  · rw [hmap, List.nodup_cons]
    exact ⟨fun h => hf (List.mem_toFinset.mpr h), hr.1⟩
  · intro r hrt
    change r ∈ (b.val, m) :: rs.map update at hrt
    rcases List.mem_cons.mp hrt with hnew | hold
    · subst r
      exact ⟨b.val_lt, by simpa [hpts, hf] using ht⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hold
      obtain ⟨hbound, htrack⟩ := hr.2 q hq
      have hval := ZMod.val_natCast_of_lt hbound
      have hne : b ≠ (q.1 : V) := fun e => hf (e ▸ row_mem hq)
      have hext := extend_sound htrack (fun h => hf (mem_erase.mp h).2)
      rw [hval] at hext
      refine ⟨hbound, ?_⟩
      change TracksD (Check.extend q.2 q.1 b.val) (q.1 : V) ((points ts).erase (q.1 : V))
      rwa [hpts, erase_insert_of_ne hne]

end Ring390.Rows
end

-- Source: mod390-four-kernel/Check390Base.lean
section
namespace Ring390.Rows

open Differences

theorem base_points (g : ℕ) : points (Check.base g) = ({0, (g : V)} : Finset V) := by
  simp [points, Check.base]

private theorem singleton_row (a x : V) :
    TracksD (Check.extend 1 a.val x.val) a {x} := by
  rw [Check.extend, gap_val, gap_val]
  exact tracksD_insert (tracksD_empty a) (Finset.notMem_empty x)

/-- Each seed row tracks differences of the singleton consisting of the other seed point. -/
theorem base_ok {g : ℕ} (hpos : 0 < g) (hlt : g < 390) : OK (Check.base g) := by
  have hv : (g : V).val = g := ZMod.val_natCast_of_lt hlt
  have hne : (g : V) ≠ 0 := by
    intro he
    rw [he, ZMod.val_zero] at hv
    omega
  refine ⟨by simp [Check.base, hne.symm], ?_⟩
  intro r hr
  simp only [Check.base, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · change 0 < 390 ∧ TracksD _ 0 ((points (Check.base g)).erase 0)
    rw [base_points]
    refine ⟨by decide, ?_⟩
    simpa [hv, hne, hne.symm] using singleton_row 0 (g : V)
  · change g < 390 ∧ TracksD _ (g : V) ((points (Check.base g)).erase (g : V))
    rw [base_points]
    refine ⟨hlt, ?_⟩
    simpa [hv, hne, hne.symm, Finset.erase_insert_of_ne] using singleton_row (g : V) 0


end Ring390.Rows
end

-- Source: mod390-four-kernel/Check390Pools.lean
section
namespace Ring390.Pools

private theorem bit_le_log {m x : ℕ} (hm : m ≠ 0) (hx : m.testBit x = true) :
    x ≤ m.log2 := by
  apply (Nat.le_log2 hm).mpr
  exact le_of_not_gt (fun h => by simp [Nat.testBit_lt_two_pow h] at hx)

/-- The descending set-bit iterator enumerates every bit of a bounded mask. -/
theorem mem_members {m x k : ℕ} (hm : m < 2^k) (hbit : m.testBit x = true) :
    x ∈ Check.members k m := by
  induction k generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this] at hbit
  | succ k ih =>
    have hne : m ≠ 0 := fun e => by simp [e] at hbit
    have hi := (Nat.log2_lt hne).mpr hm
    have hx := bit_le_log hne hbit
    rw [Check.members, if_neg hne, List.mem_cons]
    rcases lt_or_eq_of_le hx with hlt | heq
    · right
      apply ih
      · have hmod := Nat.mod_lt m (Nat.two_pow_pos m.log2)
        exact hmod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · simpa [Nat.testBit_mod_two_pow, hlt] using hbit
    · exact Or.inl heq

private theorem fold_or_false {α : Type*} (rows : List α) (f : α → ℕ) (j : ℕ)
    (h : ∀ r ∈ rows, (f r).testBit j = false) :
    (rows.foldl (fun m r => m ||| f r) 0).testBit j = false := by
  apply List.foldlRecOn (motive := fun m : ℕ => m.testBit j = false)
  · simp
  · intro m hm r hr
    simp only [Nat.testBit_or, hm, h r hr, Bool.false_or]

private theorem full_bit {y : ℕ} (hy : y < 390) : Check.full.testBit y = true :=
  (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true hy)

theorem forbidden_false {rs : List Check.Row} {y : ℕ}
    (h : ∀ r ∈ rs, (Check.rot r.2 r.1).testBit y = false) :
    (Check.forbidden rs).testBit y = false :=
  fold_or_false rs (fun r => Check.rot r.2 r.1) y h

theorem pool_bound_after (p b : ℕ) (rs : List Check.Row) (hp : p < 2^390) :
    Check.after p b rs < 2^390 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hp

theorem initial_bound {g : ℕ} (hg : g < 390) : Check.initialPool g < 2^390 := by
  have bounded : ∀ i : Fin 390, Check.initialPool i.val < 2^390 := by decide +kernel
  exact bounded ⟨g, hg⟩

/-- The order cutoff and row exclusions retain larger, admissible candidates. -/
theorem after_hit {p b y : ℕ} (rs : List Check.Row) (hy : y < 390) (hby : b < y)
    (hp : p.testBit y = true) (hforb : ∀ r ∈ rs, (Check.rot r.2 r.1).testBit y = false) :
    (Check.after p b rs).testBit y = true := by
  simp only [Check.after, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_two_pow_sub_one, full_bit hy, forbidden_false hforb, hp,
    decide_eq_false (show ¬ y < b + 1 by omega)]
  rfl

theorem initial_hit {g y : ℕ} (hy : y < 390)
    (hforb : ∀ r ∈ Check.base g, (Check.rot r.2 r.1).testBit y = false) :
    (Check.initialPool g).testBit y = true := by
  rw [Check.initialPool, Nat.testBit_xor, full_bit hy, forbidden_false hforb]
  rfl

end Ring390.Pools
end

-- Source: mod390-four-kernel/Check390Ordered.lean
section
namespace Ring390.Ordered

/-- Extend a partial set by the least unused residue, leaving only larger residues. -/
theorem exists_next_by_val {A W : Finset (ZMod 390)} (hin : W ⊆ A)
    (hcard : W.card < A.card) :
    ∃ x ∈ A, x ∉ W ∧ insert x W ⊆ A ∧ (insert x W).card = W.card + 1 ∧
      ∀ y ∈ A, y ∉ insert x W → x.val < y.val := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (A \ W) ZMod.val
    (Finset.sdiff_nonempty_of_card_lt_card hcard)
  obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.mp hx
  refine ⟨x, hxA, hxW, Finset.insert_subset hxA hin, Finset.card_insert_of_notMem hxW, ?_⟩
  intro y hy hyout
  have hnot : y ∉ W := fun h => hyout (Finset.mem_insert_of_mem h)
  have hne : x.val ≠ y.val := fun h =>
    hyout ((ZMod.val_injective 390 h) ▸ Finset.mem_insert_self x W)
  exact lt_of_le_of_ne (hmin y (Finset.mem_sdiff.mpr ⟨hy, hnot⟩)) hne

end Ring390.Ordered
end

-- Source: mod390-four-kernel/Check390Semantics.lean
section
namespace Ring390.Check

/-- For a valid extension, no old center can forbid the next point. -/
theorem forbidden_clear {B : Finset V} {rs : List Row} {y : V}
    (hU : Ring390.InternalUnique B) (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B)
    (hy : y ∈ B) (hf : y ∉ Rows.points rs) :
    ∀ r ∈ rs, (rot r.2 r.1).testBit y.val = false := by
  intro r h
  obtain ⟨hb, hm⟩ := hr.2 r h
  have ha := Rows.row_mem h
  have hya : y ≠ (r.1 : V) := fun e => hf (e ▸ ha)
  have hnew : insert y ((Rows.points rs).erase (r.1 : V)) ⊆ B.erase (r.1 : V) :=
    Finset.insert_subset (Finset.mem_erase.mpr ⟨hya, hy⟩) (Finset.erase_subset_erase _ hsub)
  have hrow := Differences.candidateBit_false (internalUnique_iff_noCollision.mp hU)
    (hsub ha) hnew hm (fun e => hf (Finset.mem_erase.mp e).2)
  have hval : (r.1 : V).val = r.1 := ZMod.val_natCast_of_lt hb
  simpa only [hval, show rot = Bits.rot from rfl] using hrow

/-- Along the path formed by repeatedly taking the least missing element of B,
every computed row tracks its center and every remaining point stays in the pool. -/
theorem covered_excludes {B : Finset V} (hcard : B.card = 7)
    (hU : Ring390.InternalUnique B) :
    ∀ (n : ℕ) (rs : List Row) (pool : ℕ), Rows.OK rs → Rows.points rs ⊆ B →
      (Rows.points rs).card + n = 7 → pool < 2^390 →
      (∀ y ∈ B, y ∉ Rows.points rs → pool.testBit y.val = true) →
      covered n rs pool = true → False := by
  intro n
  induction n with
  | zero =>
    intro rs pool hr hsub _ _ _ hc
    contradiction
  | succ n ih =>
    intro rs pool hr hsub count hp choices hc
    have hlt : (Rows.points rs).card < B.card := by omega
    obtain ⟨b, hb, hnew, hsub', hcount', hleast⟩ := Ordered.exists_next_by_val hsub hlt
    have hchoice := Pools.mem_members hp (choices b hb hnew)
    obtain ⟨ts, hnext, hrows', hpts⟩ := Rows.next_sound hU hr hsub hb hnew
    change (members 390 pool).all _ = true at hc
    have hbranch := List.all_eq_true.mp hc b.val hchoice
    rw [hnext] at hbranch
    have hsubts : Rows.points ts ⊆ B := by simpa only [hpts] using hsub'
    apply ih ts (after pool b.val ts) hrows' hsubts
    · rw [hpts, hcount']
      omega
    · exact Pools.pool_bound_after pool b.val ts hp
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpts] using hf
      exact Pools.after_hit ts y.val_lt (hleast y hy fresh)
        (choices y hy (fun e => fresh (Finset.mem_insert_of_mem e)))
        (forbidden_clear hU hrows' hsubts hy hf)
    · exact hbranch

/-- If the exhaustive five-point extension search returns true, a seven-set
containing the two seed points cannot have distinct centered sums at every anchor. -/
theorem verify_sound {g : ℕ} (hg : 0 < g) (hg' : g < 390) (hcheck : verify g = true)
    {B : Finset V} (hcard : B.card = 7) (h0 : 0 ∈ B) (hpiv : (g : V) ∈ B)
    (hU : InternalUnique B) : False := by
  have hsub : Rows.points (base g) ⊆ B := by
    rw [Rows.base_points g]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hpiv)
  apply covered_excludes hcard hU 5 (base g) (initialPool g) (Rows.base_ok hg hg') hsub _
    (Pools.initial_bound hg') _ hcheck
  · have hne : (0 : V) ≠ (g : V) := by
      intro he
      have he' := congrArg ZMod.val he
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt hg'] at he'
      omega
    simp [Rows.base_points, hne]
  · intro y hy hf
    exact Pools.initial_hit y.val_lt (forbidden_clear hU (Rows.base_ok hg hg') hsub hy hf)

end Ring390.Check
end

-- Source: mod390-four-kernel/Ring390Four.lean
section
namespace Ring390.Four

open Check

/-- Representatives not divisible by three. -/
def outsideMask : Nat :=
  2161481482773640002502164485493592528735802839979818788641734952461479594322132696397582605982258229438535021182545334

/-- Representatives having nontrivial gcd with 390. -/
def nonunitMask : Nat :=
  1239907526912130003208916474014990543833749351414963786267531556902500828479580563525082790366175029468500631603246973

/-- In the first four steps, the least available further point is an outsider. -/
def eligible (n p : Nat) : Nat := if 4 ≤ n then p &&& outsideMask else p

/-- Outsiders come before multiples of three, and each class is ordered by representative. -/
def cutoff (b : Nat) : Nat :=
  let low := 2^(b+1) - 1
  if b % 3 = 0 then outsideMask ||| low else outsideMask &&& low

def advance (p b : Nat) (ts : List Row) : Nat :=
  (p &&& rot nonunitMask b) &&& (full ^^^ (cutoff b ||| forbidden ts))

def startPool : Nat :=
  (initialPool 3 &&& nonunitMask) &&& rot nonunitMask 3

def search : Nat → List Row → Nat → Bool
  | 0, _, _ => false
  | n+1, rs, p => (members 390 (eligible (n+1) p)).all fun b =>
      match next rs b with
      | none => true
      | some ts => search n ts (advance p b ts)

def branch (b : Nat) : Bool :=
  match next (base 3) b with
  | none => true
  | some ts => search 6 ts (advance startPool b ts)

def verify : Bool := search 7 (base 3) startPool

theorem verify_of_all (h : ∀ b ∈ members 390 (eligible 7 startPool), branch b = true) :
    verify = true := List.all_eq_true.mpr h

end Ring390.Four
end

-- Source: mod390-four-kernel/Ring390FourMasks.lean
section
namespace Ring390.Four


/-- Points are ordered by class first and by their least representative second. -/
def orderKey (x : V) : Nat := if x.val % 3 ≠ 0 then x.val else x.val + 390

private theorem outside_table :
    ∀ i : Fin 390, outsideMask.testBit i.val = decide (i.val % 3 ≠ 0) := by
  decide +kernel

private theorem nonunit_table :
    ∀ i : Fin 390, nonunitMask.testBit i.val = decide (¬ i.val.Coprime 390) := by
  decide +kernel

theorem outside_hit {x : V} (hx : x.val % 3 ≠ 0) :
    outsideMask.testBit x.val = true := by
  exact (outside_table ⟨x.val, x.val_lt⟩).trans (decide_eq_true hx)

theorem nonunit_hit {x : V} (hx : ¬ IsUnit x) : nonunitMask.testBit x.val = true := by
  apply (nonunit_table ⟨x.val, x.val_lt⟩).trans
  apply decide_eq_true
  intro hc
  apply hx
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 390).mpr hc

theorem rot_nonunit_hit {a x : V} (hx : ¬ IsUnit (x-a)) :
    (Check.rot nonunitMask a.val).testBit x.val = true := by
  change (Bits.rot nonunitMask a.val).testBit x.val = true
  rw [Differences.testBit_rot nonunitMask (by decide +kernel)]
  exact nonunit_hit hx

theorem cutoff_clear_of_lt {a x : V} (h : orderKey a < orderKey x) :
    (cutoff a.val).testBit x.val = false := by
  have ho := outside_table ⟨x.val, x.val_lt⟩
  change outsideMask.testBit x.val = decide (x.val % 3 ≠ 0) at ho
  have hx := x.val_lt
  by_cases ha : a.val % 3 = 0 <;> by_cases hmod : x.val % 3 = 0
  all_goals simp [orderKey, ha, hmod] at h
  all_goals simp [cutoff, ha, Nat.testBit_two_pow_sub_one, ho, hmod, Nat.testBit_or] <;> omega


end Ring390.Four
end

-- Source: mod390-four-kernel/Ring390FourSound.lean
section
namespace Ring390.Four


private theorem key_injective : Function.Injective orderKey := by
  intro a b he
  apply ZMod.val_injective 390
  have ha := a.val_lt
  have hb := b.val_lt
  unfold orderKey at he
  split at he <;> split at he <;> omega

private def outsiders (B : Finset V) := B.filter fun x => x.val % 3 ≠ 0

private theorem key_min {B W : Finset V} (hcard : W.card < B.card) :
    ∃ b ∈ B, b ∉ W ∧ (∀ y ∈ B, y ∉ W → orderKey b ≤ orderKey y) ∧
      ∀ y ∈ B, y ∉ insert b W → orderKey b < orderKey y := by
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (B \ W) orderKey
    (Finset.sdiff_nonempty_of_card_lt_card hcard)
  obtain ⟨hbB, hbW⟩ := Finset.mem_sdiff.mp hb
  have least (y : V) (hy : y ∈ B) (hf : y ∉ W) : orderKey b ≤ orderKey y :=
    hmin y (Finset.mem_sdiff.mpr ⟨hy,hf⟩)
  refine ⟨b, hbB, hbW, least, ?_⟩
  intro y hy hf
  apply lt_of_le_of_ne (least y hy (fun h => hf (Finset.mem_insert_of_mem h)))
  intro he
  exact hf (key_injective he ▸ Finset.mem_insert_self b W)

private theorem min_outside {B W : Finset V} {b : V}
    (hmin : ∀ y ∈ B, y ∉ W → orderKey b ≤ orderKey y)
    (hpos : 0 < (outsiders B \ W).card) : b.val % 3 ≠ 0 := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hzo, hzw⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨hzB, hz3⟩ := Finset.mem_filter.mp hzo
  have hbz := hmin z hzB hzw
  change z.val % 3 ≠ 0 at hz3
  intro hb3
  unfold orderKey at hbz
  rw [if_neg (not_not_intro hb3), if_pos hz3] at hbz
  have hzlt := z.val_lt
  omega

/-- The pool contains every unused point of the putative nine-set. At least
`n - 3` of those points are outsiders, so the first four extensions survive
the additional outsider filter. The least remaining key survives every cutoff. -/
private theorem search_excludes {B : Finset V} (hcard : B.card = 9)
    (hnu : ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b - a)) (hU : InternalUnique B) :
    ∀ (n : ℕ) (rs : List Check.Row) (p : ℕ), Rows.OK rs → Rows.points rs ⊆ B →
      (Rows.points rs).card + n = 9 → n ≤ (outsiders B \ Rows.points rs).card + 3 →
      p < 2^390 → (∀ y ∈ B, y ∉ Rows.points rs → p.testBit y.val = true) →
      search n rs p = true → False := by
  intro n
  induction n with
  | zero =>
    intro rs p _ _ _ _ _ _ hc
    contradiction
  | succ n ih =>
    intro rs p hr hsub count quota hp choices hc
    obtain ⟨b,hb,hnew,hmin,hleast⟩ :=
      key_min (show (Rows.points rs).card < B.card by omega)
    have hpool := choices b hb hnew
    have hbbit : (eligible (n+1) p).testBit b.val = true := by
      by_cases hn : 4 ≤ n+1
      · have he := min_outside hmin (by omega)
        simp only [eligible, if_pos hn, Nat.testBit_and, hpool, outside_hit he, Bool.true_and]
      · simpa only [eligible, if_neg hn] using hpool
    have hbound : eligible (n+1) p < 2^390 := by
      unfold eligible
      split
      · exact lt_of_le_of_lt Nat.and_le_left hp
      · exact hp
    have hchoice := Pools.mem_members hbound hbbit
    obtain ⟨ts, hnext, hrows, hpts⟩ := Rows.next_sound hU hr hsub hb hnew
    change (Check.members 390 (eligible (n+1) p)).all _ = true at hc
    have hbranch := List.all_eq_true.mp hc b.val hchoice
    rw [hnext] at hbranch
    have hsubts : Rows.points ts ⊆ B := hpts ▸ Finset.insert_subset hb hsub
    apply ih ts (advance p b.val ts) hrows hsubts
    · rw [hpts, Finset.card_insert_of_notMem hnew]
      omega
    · rw [hpts, Finset.sdiff_insert]
      have hrem : (outsiders B \ Rows.points rs).card - 1 ≤
          ((outsiders B \ Rows.points rs).erase b).card := Finset.pred_card_le_card_erase
      omega
    · exact lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_left hp)
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpts] using hf
      have prior := choices y hy (fun h => fresh (Finset.mem_insert_of_mem h))
      have hcand := rot_nonunit_hit (hnu b hb y hy)
      have hcut := cutoff_clear_of_lt (hleast y hy fresh)
      have hforb := Pools.forbidden_false (Check.forbidden_clear hU hrows hsubts hy hf)
      have hfull : Check.full.testBit y.val = true :=
        (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true y.val_lt)
      simp only [advance, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
        prior, hcand, hcut, hforb, hfull]
      rfl
    · exact hbranch

/-- A checked search yields a centered subset-sum collision in every normalized
nine-set with pairwise nonunit differences and at least four outsiders. -/
theorem verify_sound (hc : verify = true) {B : Finset V} (hcard : B.card = 9)
    (h0 : 0 ∈ B) (h3 : 3 ∈ B) (hfour : 4 ≤ (B.filter fun x => x.val % 3 ≠ 0).card)
    (hnu : ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b-a)) : Collision B := by
  by_contra hn
  have hU := internalUnique_iff_noCollision.mpr hn
  have hrows : Rows.OK (Check.base 3) := Rows.base_ok (by decide) (by decide)
  have hsub : Rows.points (Check.base 3) ⊆ B := by
    simpa [Rows.base_points, Finset.insert_subset_iff] using And.intro h0 h3
  apply search_excludes hcard hnu hU 7 _ startPool hrows hsub _ _ _ _ hc
  · rw [Rows.base_points]; decide
  · have he : outsiders B \ Rows.points (Check.base 3) = outsiders B := by
      apply Finset.Subset.antisymm Finset.sdiff_subset
      intro z hz
      have hz3 := (Finset.mem_filter.mp hz).2
      change z.val % 3 ≠ 0 at hz3
      apply Finset.mem_sdiff.mpr ⟨hz, ?_⟩
      rw [Rows.base_points, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> exact hz3 (by decide)
    rw [he]
    change 7 ≤ (B.filter fun x => x.val % 3 ≠ 0).card + 3
    omega
  · exact lt_of_le_of_lt Nat.and_le_left
      (lt_of_le_of_lt Nat.and_le_left (Pools.initial_bound (by decide : 3 < 390)))
  · intro y hy hf
    have hi := Pools.initial_hit y.val_lt (Check.forbidden_clear hU hrows hsub hy hf)
    have hu : ¬ IsUnit y := by simpa only [sub_zero] using hnu 0 h0 y hy
    have hs := rot_nonunit_hit (hnu 3 h3 y hy)
    simp only [startPool, Nat.testBit_and, hi, nonunit_hit hu, Bool.true_and]
    exact hs


end Ring390.Four
end

-- Source: mod390-four-kernel/Ring390FourParts.lean
section
namespace Ring390.Four

open Check

def secondDomain (x : Nat) : List Nat :=
  match next (base 3) x with
  | none => []
  | some rs => members 390 (eligible 6 (advance startPool x rs))

def pairBranch (x y : Nat) : Bool :=
  match next (base 3) x with
  | none => true
  | some rs =>
    match next rs y with
    | none => true
    | some ts => search 5 ts (advance (advance startPool x rs) y ts)

def Every (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => P x ∧ Every P xs

theorem fromEvery {P : Nat → Prop} {xs : List Nat} (h : Every P xs) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

theorem branch_of_second {x : Nat} {ys : List Nat} (hd : secondDomain x = ys)
    (h : Every (fun y => pairBranch x y = true) ys) : branch x = true := by
  cases hx : next (base 3) x with
  | none => simp [branch,hx]
  | some rs =>
    simp only [branch,hx]
    change search (5+1) rs (advance startPool x rs) = true
    rw [search]
    apply List.all_eq_true.mpr
    intro y hy
    have hy' : y ∈ ys := hd ▸ (by simpa only [secondDomain,hx] using hy)
    have pair := fromEvery h y hy'
    cases hnext : next rs y <;> simpa only [pairBranch,hx,hnext] using pair

end Ring390.Four
end

-- Source: mod390-four-kernel/Ring390FourNumeric.lean and its finite pair domains
section
namespace Ring390.Four.Numeric
open Ring390.Check

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_388 : branch 388 = true := by
  apply branch_of_second (ys := []) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_385 : branch 385 = true := by
  apply branch_of_second (ys := []) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_380 : branch 380 = true := by
  apply branch_of_second (ys := [388, 385]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_377 : branch 377 = true := by
  apply branch_of_second (ys := [385]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_368 : branch 368 = true := by
  apply branch_of_second (ys := [388, 380, 377]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_365 : branch 365 = true := by
  apply branch_of_second (ys := [385, 380, 377]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_358 : branch 358 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_355 : branch 355 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 368, 365]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_338 : branch 338 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_335 : branch 335 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_328 : branch 328 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_325 : branch 325 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 338, 335]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_308 : branch 308 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_305 : branch 305 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_302 : branch 302 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_299 : branch 299 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_298 : branch 298 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 302]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_295 : branch 295 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 308, 305, 299]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_278 : branch 278 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_275 : branch 275 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 295]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_268 : branch 268 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_265 : branch 265 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 278, 275]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_250 : branch 250 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 365, 358, 355, 338, 335, 328, 325, 308, 305, 302, 298, 295, 278, 275, 268, 265]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_248 : branch 248 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_247 : branch 247 = true := by
  apply branch_of_second (ys := [388, 385, 377, 365, 358, 355, 338, 335, 328, 325, 305, 302, 299, 298, 295, 275, 268, 265]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_245 : branch 245 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 265, 250, 247]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_238 : branch 238 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 268, 265, 250, 248, 247]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_235 : branch 235 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 248, 247, 245]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_224 : branch 224 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_221 : branch 221 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 265, 248, 247, 245, 235]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_218 : branch 218 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238, 224]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_215 : branch 215 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 358, 355, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 265, 250, 248, 247, 245, 235, 224, 221]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_208 : branch 208 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 368, 358, 355, 338, 328, 325, 308, 302, 299, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 221, 218]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_205 : branch 205 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 221, 218, 215]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_188 : branch 188 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238, 224, 221, 218, 215]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_185 : branch 185 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 328, 325, 308, 305, 302, 299, 295, 278, 275, 265, 250, 248, 247, 245, 235, 224, 221, 218, 215]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_178 : branch 178 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 208, 205, 188]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_175 : branch 175 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 208, 205, 188, 185]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_172 : branch 172 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 208, 205, 188, 185, 178]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_169 : branch 169 = true := by
  apply branch_of_second (ys := [388, 385, 377, 365, 358, 355, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 215, 208, 205, 185, 178, 175]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_158 : branch 158 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 224, 221, 218, 215, 208, 188, 185, 178, 172]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_155 : branch 155 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 298, 295, 278, 275, 265, 250, 248, 247, 245, 224, 221, 218, 215, 205, 188, 185, 175, 169]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_148 : branch 148 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 268, 265, 250, 247, 238, 235, 224, 218, 208, 205, 188, 178, 175, 172, 169, 158]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_146 : branch 146 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_145 : branch 145 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 247, 238, 235, 221, 215, 208, 205, 185, 178, 175, 172, 169, 158, 155]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_143 : branch 143 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 368, 365, 358, 355, 338, 335, 328, 325, 308, 305, 302, 299, 298, 295, 278, 275, 268, 265, 248, 245, 238, 235, 224, 221, 218, 215, 208, 205, 188, 185, 178, 175, 169, 158, 155, 148, 145]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_128 : branch 128 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 250, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148, 146, 143]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_125 : branch 125 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 248, 245, 235, 224, 221, 218, 215, 205, 188, 185, 175, 169, 158, 155, 146, 145, 143]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_118 : branch 118 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 365, 358, 355, 338, 328, 325, 308, 302, 298, 295, 268, 265, 250, 248, 247, 238, 235, 224, 218, 208, 205, 188, 178, 175, 172, 169, 158, 148, 146, 145, 143, 128]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_115 : branch 115 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 305, 299, 298, 295, 268, 265, 250, 247, 245, 238, 235, 221, 215, 208, 205, 185, 178, 175, 172, 169, 155, 148, 145, 143, 128, 125]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_98 : branch 98 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 278, 275, 268, 250, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148, 146, 143, 128, 125, 118]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_95 : branch 95 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 278, 275, 265, 250, 248, 247, 245, 238, 235, 224, 221, 218, 215, 205, 188, 185, 175, 169, 158, 155, 146, 145, 143, 128, 125, 115]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_94 : branch 94 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 328, 325, 308, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 218, 208, 205, 178, 175, 172, 169, 158, 148, 146, 145, 128, 118, 115, 98]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_91 : branch 91 = true := by
  apply branch_of_second (ys := [388, 385, 377, 365, 358, 355, 338, 335, 328, 325, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 221, 215, 208, 205, 185, 178, 175, 172, 169, 155, 148, 146, 145, 143, 125, 118, 115, 95]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_88 : branch 88 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 338, 335, 328, 325, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 218, 208, 205, 188, 178, 175, 172, 169, 158, 148, 146, 145, 143, 128, 118, 115, 98, 94]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_85 : branch 85 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 335, 328, 325, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 221, 215, 208, 205, 185, 178, 175, 172, 169, 155, 148, 145, 143, 125, 118, 115, 98, 95, 94, 91]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_68 : branch 68 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 358, 338, 335, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148, 146, 143, 128, 125, 118, 98, 95, 94, 88]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_65 : branch 65 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 355, 338, 335, 308, 305, 302, 299, 295, 278, 275, 265, 250, 248, 247, 245, 235, 224, 221, 218, 215, 208, 205, 188, 185, 175, 169, 158, 155, 146, 145, 143, 128, 125, 115, 98, 95, 91, 85]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_58 : branch 58 = true := by
  apply branch_of_second (ys := [388, 385, 380, 368, 358, 355, 328, 325, 308, 305, 302, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 218, 208, 205, 188, 178, 175, 172, 169, 158, 148, 146, 145, 143, 128, 118, 115, 98, 94, 91, 88, 85, 68]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_55 : branch 55 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 365, 358, 355, 328, 325, 305, 302, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 224, 221, 215, 208, 205, 185, 178, 175, 172, 169, 155, 148, 146, 145, 143, 125, 118, 115, 95, 94, 91, 88, 85, 68, 65]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_38 : branch 38 = true := by
  apply branch_of_second (ys := [388, 380, 377, 368, 365, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148, 146, 143, 128, 125, 118, 98, 95, 94, 88, 68, 65, 58]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_35 : branch 35 = true := by
  apply branch_of_second (ys := [385, 380, 377, 368, 365, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 265, 250, 248, 247, 245, 235, 224, 221, 218, 215, 205, 188, 185, 178, 175, 169, 158, 155, 146, 145, 143, 128, 125, 115, 98, 95, 91, 85, 68, 65, 55]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_28 : branch 28 = true := by
  apply branch_of_second (ys := [388, 385, 380, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 275, 268, 265, 250, 248, 247, 238, 235, 224, 218, 208, 205, 188, 178, 175, 172, 169, 158, 148, 146, 145, 143, 128, 118, 115, 98, 94, 91, 88, 85, 68, 58, 55, 38]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_25 : branch 25 = true := by
  apply branch_of_second (ys := [388, 385, 380, 377, 358, 355, 335, 328, 325, 305, 299, 298, 295, 275, 268, 265, 250, 247, 245, 238, 235, 221, 215, 208, 205, 185, 178, 175, 172, 169, 155, 148, 145, 143, 125, 118, 115, 95, 94, 91, 88, 85, 65, 58, 55, 38, 35]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_16 : branch 16 = true := by
  apply branch_of_second (ys := [388, 385, 368, 358, 355, 338, 328, 325, 308, 302, 298, 295, 278, 268, 265, 250, 248, 247, 238, 235, 224, 221, 218, 208, 205, 188, 185, 178, 175, 172, 169, 158, 148, 146, 145, 128, 118, 115, 98, 94, 91, 88, 85, 68, 58, 55, 38, 28, 25]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_13 : branch 13 = true := by
  apply branch_of_second (ys := [388, 385, 368, 365, 358, 355, 338, 335, 328, 325, 308, 305, 299, 298, 295, 278, 275, 268, 265, 250, 248, 247, 245, 238, 235, 221, 218, 215, 208, 205, 188, 185, 178, 175, 172, 169, 158, 155, 148, 145, 143, 128, 125, 118, 115, 98, 95, 94, 91, 88, 85, 68, 65, 58, 55, 38, 35, 28, 25]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_8 : branch 8 = true := by
  apply branch_of_second (ys := [380, 377, 368, 365, 358, 338, 335, 328, 308, 305, 302, 299, 298, 278, 275, 268, 250, 248, 245, 238, 224, 221, 218, 215, 208, 188, 185, 178, 172, 158, 155, 148, 146, 143, 128, 125, 118, 98, 95, 94, 88, 68, 65, 58, 38, 35, 28]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem checked_5 : branch 5 = true := by
  apply branch_of_second (ys := [380, 377, 368, 365, 355, 338, 335, 325, 308, 305, 302, 299, 295, 278, 275, 265, 250, 248, 247, 245, 235, 224, 221, 218, 215, 205, 188, 185, 175, 169, 158, 155, 148, 146, 145, 143, 128, 125, 115, 98, 95, 91, 85, 68, 65, 55, 38, 35, 25, 13]) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem verified : verify = true := by
  apply verify_of_all
  rw [show members 390 (eligible 7 startPool) = [388, 385, 380, 377, 368, 365, 358, 355, 338, 335, 328, 325, 308, 305, 302, 299, 298, 295, 278, 275, 268, 265, 250, 248, 247, 245, 238, 235, 224, 221, 218, 215, 208, 205, 188, 185, 178, 175, 172, 169, 158, 155, 148, 146, 145, 143, 128, 125, 118, 115, 98, 95, 94, 91, 88, 85, 68, 65, 58, 55, 38, 35, 28, 25, 16, 13, 8, 5] by decide +kernel]
  apply fromEvery
  exact ⟨checked_388, checked_385, checked_380, checked_377, checked_368, checked_365, checked_358, checked_355, checked_338, checked_335, checked_328, checked_325, checked_308, checked_305, checked_302, checked_299, checked_298, checked_295, checked_278, checked_275, checked_268, checked_265, checked_250, checked_248, checked_247, checked_245, checked_238, checked_235, checked_224, checked_221, checked_218, checked_215, checked_208, checked_205, checked_188, checked_185, checked_178, checked_175, checked_172, checked_169, checked_158, checked_155, checked_148, checked_146, checked_145, checked_143, checked_128, checked_125, checked_118, checked_115, checked_98, checked_95, checked_94, checked_91, checked_88, checked_85, checked_68, checked_65, checked_58, checked_55, checked_38, checked_35, checked_28, checked_25, checked_16, checked_13, checked_8, checked_5, True.intro⟩


end Ring390.Four.Numeric
end

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1.H3 := by
  intro B nine zero three nonunit outside
  exact Ring390.Four.verify_sound Ring390.Four.Numeric.verified nine zero three outside nonunit
