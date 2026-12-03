import CliqueSoundMasks
import CliqueBoardSound

namespace Mod330.CliqueSound

/-- A bounded distinct list of four increasing points of a bad set reaches a
true board whenever its core also consists of members and its start mask
covers the four outsiders. -/
theorem board_of_bad {A : Finset V} (hA : Bad A) {xs : List ℕ} {a b c d pool : ℕ}
    (hn : (xs ++ [a,b,c,d]).Nodup)
    (hr : ∀ x ∈ xs ++ [a,b,c,d], x < 330)
    (hm : ∀ x ∈ xs ++ [a,b,c,d], (x : V) ∈ A)
    (hpool : pool < 2^330) (hc : ∀ x ∈ [a,b,c,d], pool.testBit x = true)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : CliqueGraph.board xs pool = true := by
  obtain ⟨hxs,_,hdis⟩ := List.nodup_append.mp hn
  have hrx x (hx : x ∈ xs) := hr x (List.mem_append_left _ hx)
  have hrs x (hx : x ∈ [a,b,c,d]) := hr x (List.mem_append_right _ hx)
  have hmx x (hx : x ∈ xs) := hm x (List.mem_append_left _ hx)
  have hms x (hx : x ∈ [a,b,c,d]) := hm x (List.mem_append_right _ hx)
  have hf x (hx : x ∈ [a,b,c,d]) : (x : V) ∉ points xs := by
    intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact hdis y hy x hx (cast_inj_in_range (hrx y hy) (hrs x hx) he)
  obtain ⟨m,hcore,hok⟩ := coreBounds_ok hA hxs hrx hmx
  apply CliqueGraph.board_of_four hcore hpool _ _ hab hbc hcd (legalNine_ok hA hn hr hm)
  · intro x hx
    have hv := ZMod.val_natCast_of_lt (n := 330) (hrs x hx)
    rw [← hv]
    apply pool_bit_of_ok hok (hms x hx) (hf x hx)
    simpa only [hv] using hc x hx
  · intro x hx
    obtain ⟨r,hout,hy⟩ := outgoing_ok hA hxs hrx hmx hok (hms x hx) (hf x hx)
    rw [ZMod.val_natCast_of_lt (hrs x hx)] at hout
    refine ⟨r,hout,?_⟩
    intro y hys hyx
    have hyx' : (y : V) ≠ (x : V) :=
      fun he => hyx (cast_inj_in_range (hrs y hys) (hrs x hx) he)
    simpa only [ZMod.val_natCast_of_lt (hrs y hys)] using hy _ (hms y hys) (hf y hys) hyx'

#print axioms board_of_bad
end Mod330.CliqueSound
