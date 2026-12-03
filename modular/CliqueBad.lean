import CliqueQuadSort
import CliqueSoundBoard

namespace Mod330.CliqueGraph
open Finset CliqueSound

theorem board_of_bad_of_four {xs : List ℕ} {pool : ℕ} {A : Finset V} (ha : Bad A)
    (hxs : ∀ n ∈ xs, n < 330) (hn : (xs.map (fun n : ℕ => (n:V))).Nodup)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) (hbound : pool < 2^330)
    (hm : ∀ y ∈ A \ points xs, pool.testBit y.val = true) : board xs pool = true := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,distinct,extra⟩ := sorted_outsiders ha hsub hw
  have coreMem {x : ℕ} (hx : x ∈ xs) : (x:V) ∈ points xs :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have both : (xs++[a,b,c,d]).Nodup := by
    refine List.nodup_append'.mpr ⟨List.Nodup.of_map _ hn,distinct,?_⟩
    intro x hx hy
    exact (mem_sdiff.mp (extra x hy).2).2 (coreMem hx)
  apply board_of_bad ha both _ _ hbound _ hab hbc hcd
  · intro x hx
    exact (List.mem_append.mp hx).elim (hxs x) (fun h => (extra x h).1)
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => hsub (coreMem h))
      (fun h => (mem_sdiff.mp (extra x h).2).1)
  · intro x hx
    obtain ⟨hxb,hxt⟩ := extra x hx
    simpa only [ZMod.val_natCast_of_lt hxb] using hm (x:V) hxt

end Mod330.CliqueGraph
#print axioms Mod330.CliqueGraph.board_of_bad_of_four
