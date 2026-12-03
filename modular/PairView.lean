import OutsideSectors
import OutsideModel

namespace Mod330.PairView
open OutsideModel OutsideSectors

abbrev Data := Frame × List Nat × List Nat

def atPair (x y : Nat) : Data :=
  let t := advance start x
  let xx := trim t x (tailOf x outs)
  let u := advance t y
  (u, trim u y (tailOf y xx), trim u y (trim t x ins))

def run (v : Data) : Nat :=
  OutsideScan.count advance trim finish 1 v.1 v.2.1 v.2.2

set_option maxRecDepth 100000 in
theorem sector_eq (x y : Nat) : sector advance trim finish 1 start outs ins x y = run (atPair x y) :=
  rfl

def leaf (v : Data) (z : Nat) : Nat :=
  let t := advance v.1 z
  finish t (trim t z (tailOf z v.2.1) ++ trim t z v.2.2)

theorem clear_of_leaves (v : Data) (hn : v.2.1.Nodup)
    (h : ∀ z ∈ v.2.1, leaf v z = 0) : run v = 0 := by
  unfold run
  rw [OutsideScan.count]
  apply scan_zero
  intro pre z post he
  have hz : z ∈ v.2.1 := by rw [he]; simp
  have ht : tailOf z v.2.1 = post := by
    rw [he] at hn ⊢
    exact tailOf_split pre z post hn
  simpa only [leaf,ht,Nat.zero_le,if_true,OutsideScan.count] using h z hz

#print axioms clear_of_leaves

end Mod330.PairView
