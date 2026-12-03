import FinishIndex
import MergeFacts

namespace Mod330.CompleteShape
open OutsideModel OutsideSectors

theorem of_domain (f : FinishIndex.Finish) (keys : List (Nat × Nat))
    (he : domain advance trim start outs = keys)
    (hh : AllFacts.Every (fun p : Nat × Nat => sector advance trim f 1 start outs ins p.1 p.2 = 0) keys) :
    OutsideScan.count advance trim f 3 start outs ins = 0 := by
  apply OutsideSectors.zero_of_domain advance trim f 1 start outs ins
  · exact ((List.nodup_range.filter _).filter _).filter _
  · intro s b xs hn; exact hn.filter _
  · intro p hp
    apply AllFacts.get hh p
    rwa [←he]

#print axioms of_domain
end Mod330.CompleteShape
