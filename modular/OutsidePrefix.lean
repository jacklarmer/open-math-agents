import OutsideModel
import CliqueSoundFacts
import OutsideMask
import PackingSound
import Coverage

namespace Mod330.OutsidePrefix
open Finset OutsideModel

def rows (s : Frame) : List Packing.FixedRow := [(0,s.zeroMask),(3,s.threeMask)]

structure Live (A : Finset V) (s : Frame) (W : Finset V) : Prop where
  points : CliqueSound.points s.points = W
  sub : W ⊆ A
  bounds : ∀ n ∈ s.points, n < 330
  nodup : (s.points.map (fun n : ℕ => (n : V))).Nodup
  tracks : Packing.RowsTrack (rows s) W

private theorem shift_val (m : ℕ) (d : V) : shift m d.val = Packing.enlarged m d := by
  have h : (330-d.val)%330 = (-d).val := by simpa using (raw_sub_val (0 : V) d)
  change (m ||| Bits.rot m d.val ||| Bits.rot m ((330-d.val)%330)) = _
  rw [h]
  rfl

private theorem rows_step (s : Frame) (b : V) :
    rows (advance s b.val) = Packing.advanceRows (rows s) b := by
  have h3 : (b.val+327)%330 = (b-(3:V)).val := by
    rw [← raw_sub_val b (3:V),show (3:V).val = 3 by decide]
    congr 1
  simp only [rows,advance,Packing.advanceRows,List.map_cons,List.map_nil,sub_zero,h3,shift_val]

theorem advance_live {A : Finset V} {s : Frame} {W : Finset V} (b : V)
    (live : Live A s W) (hb : b ∈ A) (hf : b ∉ W) :
    Live A (advance s b.val) (insert b W) := by
  constructor
  · simp [advance,live.points]
  · exact insert_subset hb live.sub
  · intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact b.val_lt
    · exact live.bounds n hn
  · change (((b.val : ℕ) : V) :: s.points.map (fun n : ℕ => (n : V))).Nodup
    rw [ZMod.natCast_zmod_val,List.nodup_cons]
    refine ⟨?_,live.nodup⟩
    intro h
    exact hf (live.points ▸ (show b ∈ CliqueSound.points s.points from List.mem_toFinset.mpr h))
  · rw [rows_step]
    exact Packing.advanceRows_tracks live.tracks hf

theorem seed_live {A : Finset V} (hA : Bad A) (h3 : (3 : V) ∈ A) :
    Live A start {0,3} := by
  constructor
  · rfl
  · exact insert_subset hA.2.1 (singleton_subset_iff.mpr h3)
  · decide
  · decide
  · exact Packing.pairRows_track (by decide : (3:V) ≠ 0)

private theorem mem_trim {A W : Finset V} {s : Frame} (hA : Bad A)
    (live : Live A s W) (b y : V) (hb : b ∈ A) (hy : y ∈ A) (hf : y ∉ W)
    (hban : s.banned.testBit y.val = false) {tail : List ℕ} (hin : y.val ∈ tail) :
    y.val ∈ trim s b.val tail := by
  have ha := Packing.allowed_of_completion hA.2.2.2.2 live.sub live.tracks hy hf
  have hr := raw_gcd_ne_one (hA.2.2.2.1 b hb y hy)
  have hgcd : (y.val+330-b.val).gcd 330 ≠ 1 := by rwa [Nat.gcd_comm,Nat.gcd_rec]
  have hs : s.zeroMask.testBit y.val = false ∧ s.threeMask.testBit y.val = false := by
    simpa [Packing.allowed,rows] using ha
  apply List.mem_filter.mpr
  exact ⟨hin,by simp [hgcd,Nat.testBit_or,hs.1,hs.2,hban]⟩

theorem trim_safe {A : Finset V} (hA : Bad A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    {s : Frame} {W : Finset V} (b y : V) (tail : List ℕ)
    (live : Live A s W) (hb : b ∈ A) (hf : b ∉ W) (hy : y ∈ A)
    (hyf : y ∉ insert b W) (hin : y.val ∈ tail) :
    y.val ∈ trim (advance s b.val) b.val tail := by
  have live' := advance_live b live hb hf
  apply mem_trim hA live' b y hb hy hyf _ hin
  change (cap (advance s b.val).points b.val).testBit y.val = false
  exact OutsideModel.cap_fresh hA he live'.nodup live'.bounds
    (live'.points.symm ▸ live'.sub) hy (fun hh => hyf (live'.points ▸ hh)) b.val

theorem pool_covers {A : Finset V} (hA : Bad A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4) (h3 : (3:V) ∈ A)
    (y : V) (hy : y ∈ A \ {0,3}) : y.val ∈ pool := by
  obtain ⟨hyA,hf⟩ := mem_sdiff.mp hy
  have li := seed_live hA h3
  have hc (b : ℕ) : (cap start.points b).testBit y.val = false :=
    OutsideModel.cap_fresh hA he li.nodup li.bounds (li.points.symm ▸ li.sub) hyA
      (fun hh => hf (li.points ▸ hh)) b
  have hb : start.banned.testBit y.val = false := by
    change ((cap start.points 0) ||| (cap start.points 3)).testBit y.val = false
    simp only [Nat.testBit_or,hc,Bool.false_or]
  apply mem_trim hA li (0 : V) y hA.2.1 hyA hf hb
  apply mem_trim hA li (3 : V) y h3 hyA hf hb
  exact List.mem_range.mpr y.val_lt

theorem trim_bounded (s : Frame) (b : ℕ) (tail : List ℕ)
    (ht : ∀ n ∈ tail, n < 330) (n : ℕ) (hn : n ∈ trim s b tail) : n < 330 :=
  ht n (List.mem_filter.mp hn).1

theorem pool_bounded (n : ℕ) (hn : n ∈ pool) : n < 330 :=
  List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hn).1).1

#print axioms advance_live
#print axioms trim_safe
#print axioms pool_covers
end Mod330.OutsidePrefix
