import FirstCache
import FinishIndex

namespace Mod330.FirstCache
open OutsideModel OutsideSectors

/-- A computed first-stage value can be reused in every sector with that
first coordinate. -/
theorem close (f : FinishIndex.Finish) (x y : Nat) (d : PairView.Data)
    (hd : d = atFirst x) (h : FinishIndex.run f (second d y) = 0) :
    sector advance trim f 1 start outs ins x y = 0 := by
  rw [FinishIndex.sector_eq,atPair_eq,← hd]
  exact h

/-- Each checked leaf is indexed in the cached pair's own continuation list. -/
theorem close_below (f : FinishIndex.Finish) (n x y : Nat) (d : PairView.Data)
    (hd : d = atFirst x) (hlen : (second d y).2.1.length = n)
    (hc : PairIndex.Below
      (fun i => FinishIndex.leaf f (second d y) (((second d y).2.1[i]?).getD 0) = 0) n) :
    sector advance trim f 1 start outs ins x y = 0 := by
  have he : PairView.atPair x y = second d y := by rw [hd,atPair_eq]
  apply FinishIndex.close_below f n x y
  · simpa only [he] using hlen
  · simpa only [PairIndex.nth,he] using hc

#print axioms close
#print axioms close_below
end Mod330.FirstCache
