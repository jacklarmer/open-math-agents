import OutsideTransfer
import OutsidePrefix
import CliqueBad
import OneRoot

namespace Mod330

/-- Every normalized counterexample yields an accepting leaf of the concrete
three-outsider, four-clique computation. -/
theorem positive_outside_count {A : Finset V} (hA : Bad A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4) (h3 : (3:V) ∈ A) :
    0 < OutsideModel.count := by
  apply Outside.positive_at_seed hA (OutsidePrefix.Live A) OutsidePrefix.advance_live
    (OutsidePrefix.trim_safe hA he) OutsidePrefix.trim_bounded _
    (OutsidePrefix.seed_live hA h3) OutsidePrefix.pool_bounded (OutsidePrefix.pool_covers hA he h3)
  intro s W pool live hcard hsmall hc
  have hw : (CliqueSound.points s.points).card = 5 := by rw [live.points,hcard]
  have safe := CliqueGraph.board_of_bad_of_four hA live.bounds live.nodup
    (live.points.symm ▸ live.sub) hw (OutsideModel.mask_lt hsmall)
    (fun y hy => OutsideModel.mask_bit (hc y (by simpa only [live.points] using hy)))
  simp [OutsideModel.finish,safe]

/-- A zero certificate for this one closed numerical count implies the
literal registered modulus-330 statement. -/
theorem registered_of_outside_count (checked : OutsideModel.count = 0) :
    ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) → CapacityViolation A :=
  registered_of_normalized_three fun _ hA he h3 _ =>
    (Nat.ne_of_gt (positive_outside_count hA he h3)) checked

#print axioms positive_outside_count
#print axioms registered_of_outside_count
end Mod330
