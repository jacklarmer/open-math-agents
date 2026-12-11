import Check462Base
import Check462Pools
import Check462Ordered

namespace Mod462.Check

/-- For a valid extension, no old center can forbid the next point. -/
theorem forbidden_clear {B : Finset V} {rs : List Row} {y : V}
    (hU : Mod462.InternalUnique B) (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B)
    (hy : y ∈ B) (hf : y ∉ Rows.points rs) :
    ∀ r ∈ rs, (rot r.2 r.1).testBit y.val = false := by
  intro r h
  obtain ⟨hb, hm⟩ := hr.2 r h
  have ha := Rows.row_mem h
  have hya : y ≠ (r.1 : V) := fun e => hf (e ▸ ha)
  have hnew : insert y ((Rows.points rs).erase (r.1 : V)) ⊆ B.erase (r.1 : V) :=
    Finset.insert_subset (Finset.mem_erase.mpr ⟨hya, hy⟩) (Finset.erase_subset_erase _ hsub)
  have hrow := Differences.candidateBit_false (internalUnique_iff_noCollision.mp hU)
    (hsub ha) hnew hm (fun e => hf (Finset.mem_erase.mp e).2)
  have hval : (r.1 : V).val = r.1 := ZMod.val_natCast_of_lt hb
  simpa only [hval, show rot = Bits.rot from rfl] using hrow

end Mod462.Check
