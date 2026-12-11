import Census3581
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace Mod462.Census

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
set_option Elab.async false

private def setKey (s : Finset V) : Nat := ∑ x ∈ s, 2 ^ (461 - x.val)

/-- Adjacent keys decrease strictly in the recorded order. The keys depend on
the underlying finite sets, so distinct keys also distinguish the sets. -/
private theorem keys_ordered :
    ((representatives.map List.toFinset).map setKey).IsChain (· > ·) := by decide +kernel

theorem distinct_sets : (representatives.map List.toFinset).Nodup :=
  List.Nodup.of_map setKey (List.isChain_iff_pairwise.mp keys_ordered).nodup

theorem distinct_rows : representatives.Nodup := List.Nodup.of_map _ distinct_sets

end Mod462.Census

#print axioms Mod462.Census.distinct_sets
