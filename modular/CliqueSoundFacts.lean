import PairGraph
import Coverage

namespace Mod330.CliqueSound

open Finset Bits Differences

def points (xs : List ℕ) : Finset V := (xs.map (fun x : ℕ => (x : V))).toFinset

@[simp] theorem points_nil : points [] = ∅ := rfl

@[simp] theorem points_cons (x : ℕ) (xs : List ℕ) :
    points (x :: xs) = insert (x : V) (points xs) := by simp [points]

theorem cast_inj_in_range {x y : ℕ} (hx : x < 330) (hy : y < 330)
    (he : (x : V) = (y : V)) : x = y := by
  simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using congrArg ZMod.val he

theorem points_sub {A : Finset V} {xs : List ℕ} (hs : ∀ x ∈ xs, (x : V) ∈ A) :
    points xs ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact hs y hy

theorem old_constraint {A X : Finset V} {a b c : V} {m : ℕ}
    (hn : ¬ Collision A) (hX : X ⊆ A) (ha : a ∈ X)
    (hb : b ∈ A) (hbX : b ∉ X) (hc : c ∈ A) (hcX : c ∉ X) (hcb : c ≠ b)
    (hm : TracksD m a (X.erase a)) :
    (rot m a.val).testBit b.val = false ∧ m.testBit (c-b).val = false ∧
      (rot m (2*a).val).testBit (c+b).val = false := by
  have hba : b ≠ a := fun h => hbX (h ▸ ha)
  have hca : c ≠ a := fun h => hcX (h ▸ ha)
  have hbs : insert b (X.erase a) ⊆ A.erase a :=
    insert_subset (mem_erase.mpr ⟨hba,hb⟩) (erase_subset_erase _ hX)
  have hb' : b ∉ X.erase a := fun h => hbX (mem_erase.mp h).2
  have hc' : c ∉ insert b (X.erase a) := by simp [hcb,hcX]
  have hcs := insert_subset (mem_erase.mpr ⟨hca,hc⟩) hbs
  have hp := PairGraph.pair_bits_false hn (hX ha) hcs hm hb' hc'
  exact ⟨candidateBit_false hn (hX ha) hbs hm hb', hp.1, by
    rw [testBit_rot _ hm.1]; exact hp.2⟩

theorem fresh_constraint {A X : Finset V} {b c : V} {m : ℕ}
    (hn : ¬ Collision A) (hX : X ⊆ A)
    (hb : b ∈ A) (hbX : b ∉ X) (hc : c ∈ A) (hcX : c ∉ X) (hcb : c ≠ b)
    (hm : TracksD m b X) : (rot m b.val).testBit c.val = false := by
  exact candidateBit_false hn hb
    (insert_subset (mem_erase.mpr ⟨hcb,hc⟩) (fun x hx =>
      mem_erase.mpr ⟨fun e => hbX (e ▸ hx),hX hx⟩)) hm hcX

theorem union_erase_cons (X Y : Finset V) (a b : V) (hb : b ≠ a) :
    insert b X ∪ Y.erase a = X ∪ (insert b Y).erase a := by
  ext z
  simp only [mem_union, mem_insert, mem_erase]
  grind

theorem raw_twice (a : V) : (2*a.val)%330 = (2*a).val := by
  rw [ZMod.val_mul]
  rfl

theorem raw_neg (a : V) : (330-a.val)%330 = (-a).val := by
  simpa only [ZMod.val_zero, Nat.zero_add, zero_sub] using raw_sub_val (0 : V) a

theorem raw_mod_cast (x : ℕ) (h : x < 330) : (x : V).val = x := ZMod.val_natCast_of_lt h

theorem old_and_fresh_step {A X : Finset V} {a x : V} {m : ℕ}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : X ⊆ A.erase a)
    (hx : x ∈ A) (hxa : x ≠ a) (hxf : x ∉ X) (hm : TracksD m a X) :
    m.testBit ((x.val + 330 - a.val) % 330) = false ∧
    TracksD (m ||| rot m ((x.val + 330 - a.val) % 330) |||
      rot m ((a.val + 330 - x.val) % 330)) a (insert x X) := by
  rw [raw_sub_val x a, raw_sub_val a x]
  exact ⟨differenceBit_false hn ha (insert_subset (mem_erase.mpr ⟨hxa,hx⟩) hX) hm hxf,
    tracksD_insert hm hxf⟩

theorem distinct_from_tail {x : ℕ} {xs : List ℕ} (hn : (x::xs).Nodup)
    (hx : x < 330) (hxs : ∀ y ∈ xs, y < 330) {y : ℕ} (hy : y ∈ xs) :
    (y : V) ≠ (x : V) := by
  intro he
  exact (List.nodup_cons.mp hn).1 ((cast_inj_in_range (hxs y hy) hx he) ▸ hy)

#print axioms old_constraint
#print axioms fresh_constraint
end Mod330.CliqueSound
