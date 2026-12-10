import TwoOutside462

/- Signed-difference rows specialize the signed modulus-130 proof archived at
jacklarmer/open-math-agents commit 91fb572751bd574c95fe3691a0bb47721f3e7833. -/
namespace Mod154.FullAnchors

open Finset Differences

theorem rotate_at (m : BitVec 154) (d z : V) :
    (m.rotateLeft d.val).getLsbD z.val = m.getLsbD (z - d).val := by
  rw [BitVec.getLsbD_rotateLeft_of_le d.val_lt]
  by_cases h : z.val < d.val
  · have hd : d ≠ 0 := by intro hd; simp [hd] at h
    let _ : NeZero d := ⟨hd⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
    have hz := z.val_lt
    have hd' := d.val_lt
    simp [h, Nat.add_comm, Nat.mod_eq_of_lt (show 154 - d.val + z.val < 154 by omega)]
  · simp [h, z.val_lt, ZMod.val_sub (le_of_not_gt h)]

def rot (s d : ℕ) : ℕ := ((s <<< d) &&& (2^154 - 1)) ||| (s >>> (154-d))

theorem rot_toNat (m : BitVec 154) (d : ℕ) (hd : d < 154) :
    rot m.toNat d = (m.rotateLeft d).toNat := by
  simp only [rot, BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hd, Nat.and_two_pow_sub_one_eq_mod]

def TracksD (m : ℕ) (a : V) (X : Finset V) : Prop :=
  m < 2^154 ∧ ∀ z : V, m.testBit z.val = true ↔ Difference a X z

theorem testBit_rot (m : ℕ) (hm : m < 2^154) (d z : V) :
    (rot m d.val).testBit z.val = m.testBit (z-d).val := by
  let v := BitVec.ofNatLT m hm
  change (rot v.toNat d.val).testBit z.val = v.getLsbD (z-d).val
  rw [rot_toNat v d.val d.val_lt]
  exact rotate_at v d z

theorem rot_lt (m : ℕ) (hm : m < 2^154) (d : V) : rot m d.val < 2^154 := by
  let v := BitVec.ofNatLT m hm
  change rot v.toNat d.val < 2^154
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
  refine ⟨by decide, fun z => ?_⟩
  have one : ∀ y : V, Nat.testBit 1 y.val = true ↔ 0 = y := by decide +kernel
  simpa [Difference,centeredSum] using one z

theorem tracksD_insert {m : ℕ} {a x : V} {X : Finset V}
    (hm : TracksD m a X) (hx : x ∉ X) :
    TracksD (m ||| rot m (x-a).val ||| rot m (a-x).val) a (insert x X) := by
  refine ⟨Nat.or_lt_two_pow (Nat.or_lt_two_pow hm.1 (rot_lt m hm.1 _)) (rot_lt m hm.1 _), ?_⟩
  intro z
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_rot _ hm.1, hm.2]
  exact (difference_insert hx).symm

def mask (a : V) : List V → ℕ
  | [] => 1
  | x :: xs => let m := mask a xs; m ||| rot m (x-a).val ||| rot m (a-x).val

theorem tracks_mask (a : V) (xs : List V) (hn : xs.Nodup) :
    TracksD (mask a xs) a xs.toFinset := by
  induction xs with
  | nil => simpa [mask] using tracksD_empty a
  | cons x xs ih =>
    obtain ⟨fresh, hs⟩ := List.nodup_cons.mp hn
    simpa only [mask,List.toFinset_cons] using
      (tracksD_insert (a:=a) (x:=x) (ih hs) (by simpa using fresh))

def fullPoints (xs : List V) : Finset V :=
  xs.toFinset.filter fun a => mask a (xs.filter (· != a)) = 2^154-1

theorem fullPoints_subset (xs : List V) : fullPoints xs ⊆ xs.toFinset := Finset.filter_subset _ _

theorem fullPoints_sound {xs : List V} (hn : xs.Nodup) {a : V} (ha : a ∈ fullPoints xs) :
    ∀ z : V, Difference a (xs.toFinset.erase a) z := by
  have hm := tracks_mask a (xs.filter (· != a)) (hn.filter _)
  have filter_eq : (xs.filter (· != a)).toFinset = xs.toFinset.erase a := by
    ext y
    simp [and_comm]
  rw [filter_eq, (Finset.mem_filter.mp ha).2] at hm
  intro z
  apply (hm.2 z).mp
  simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using z.val_lt

theorem mem_fullPoints_iff {xs : List V} (hn : xs.Nodup) {a : V} :
    a ∈ fullPoints xs ↔ a ∈ xs.toFinset ∧ ∀ z : V, Difference a (xs.toFinset.erase a) z := by
  constructor
  · intro h
    exact ⟨fullPoints_subset xs h, fullPoints_sound hn h⟩
  · rintro ⟨ha, all⟩
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    have track := tracks_mask a (xs.filter (· != a)) (hn.filter _)
    have same : (xs.filter (· != a)).toFinset = xs.toFinset.erase a := by
      ext y
      simp [and_comm]
    rw [same] at track
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 154
    · rw [decide_eq_true hi]
      simpa only [ZMod.val_natCast_of_lt hi] using (track.2 (i : V)).mpr (all (i : V))
    · rw [decide_eq_false hi]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le track.1 (Nat.pow_le_pow_right (by decide) (by omega)))

end Mod154.FullAnchors

#print axioms Mod154.FullAnchors.fullPoints_sound
#print axioms Mod154.FullAnchors.mem_fullPoints_iff
