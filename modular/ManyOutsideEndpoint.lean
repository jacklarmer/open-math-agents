import OutsideAffineCount
import ChildCross
import CliqueOutsideChild

namespace Mod330

/-- The exact closed computation used for the at-least-four-outsider child
selects an outsider first inside the terminal clique. -/
theorem many_outsider_collision
    (checked : OutsideAffineModel.count true
      (CliqueGraph.firstMarked CliqueGraph.outsideThree) = 0)
    {A : Finset V} (hcard : A.card=9) (h0 : (0:V)∈A) (h3 : (3:V)∈A)
    (hgen : AddSubgroup.closure (A : Set V)=⊤)
    (hunit : ∀ x∈A, ∀ y∈A, ¬IsUnit (y-x))
    (he : (A.filter fun x => x.val%2=0).card ≤ 4) (hc : 4 ≤ outsideCount A) :
    Collision A := by
  by_contra hn
  have hA : Bad A := ⟨hcard,h0,hgen,hunit,hn⟩
  apply (Nat.ne_of_gt (OutsideAffineModel.child_positive hA he h3 (cross_three_of_bad hA) ?_)) checked
  intro B hB hcnt xs pool hxs hnod hsub hsize hz hthree bound cover
  exact AtLeastFourTail.firstOutside_of_bad hB hxs hnod hsub hsize bound cover
    (show 4 ≤ outsideCount B by rw [hcnt]; exact hc)
    (AtLeastFourTail.pivot_core_bound hsize hz hthree)

#print axioms many_outsider_collision
end Mod330
