import PairIndex

namespace Mod330.FinishIndex
open OutsideModel OutsideSectors PairView PairIndex

abbrev Finish := Frame → List Nat → Nat

def leaf (f : Finish) (v : Data) (z : Nat) : Nat :=
  let t := advance v.1 z
  f t (trim t z (tailOf z v.2.1) ++ trim t z v.2.2)

def run (f : Finish) (v : Data) :=
  OutsideScan.count advance trim f 1 v.1 v.2.1 v.2.2

set_option maxRecDepth 100000 in
theorem sector_eq (f : Finish) (x y : Nat) :
    sector advance trim f 1 start outs ins x y = run f (atPair x y) := rfl

theorem clear_of_leaves (f : Finish) (v : Data) (hn : v.2.1.Nodup)
    (h : ∀ z ∈ v.2.1, leaf f v z = 0) : run f v = 0 := by
  unfold run
  rw [OutsideScan.count]
  apply scan_zero
  intro pre z post he
  have hz : z ∈ v.2.1 := by rw [he]; simp
  have ht : tailOf z v.2.1 = post := by
    rw [he] at hn ⊢
    exact tailOf_split pre z post hn
  simpa only [leaf,ht,Nat.zero_le,if_true,OutsideScan.count] using h z hz

theorem close_below (f : Finish) (n x y : Nat) (hlen : (atPair x y).2.1.length = n)
    (hc : Below (fun i => leaf f (atPair x y) (nth x y i) = 0) n) :
    sector advance trim f 1 start outs ins x y = 0 := by
  rw [sector_eq]
  apply clear_of_leaves _ _ (pair_nodup x y)
  intro z hz
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hz
  have h := get_below hc ⟨i,hlen ▸ hi⟩
  simpa only [nth, List.getElem?_eq_getElem hi, Option.getD_some, he] using h

#print axioms close_below
end Mod330.FinishIndex
