import AtLeastFourTail
import CliqueOutsideFirstSound
import CliqueOutsideMask

namespace Mod330.AtLeastFourTail

open CliqueSound CliqueGraph

/-- In the registered case with at least four outsiders, choose a fourth
outsider first from the remainder of the five-point core. -/
theorem firstOutside_of_bad {xs : List ℕ} {pool : ℕ} {A : Finset V} (ha : Bad A)
    (hxs : ∀ n ∈ xs, n < 330) (hn : (xs.map (fun n : ℕ => (n:V))).Nodup)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) (hbound : pool < 2^330)
    (hm : ∀ y ∈ A \ points xs, pool.testBit y.val = true)
    (hout : 4 ≤ outsiderCount A) (hcore : outsiderCount (points xs) ≤ 3) :
    firstMarked outsideThree xs pool = true := by
  obtain ⟨a,haout,ha3⟩ := tail_outsider hsub hout hcore
  exact firstMarked_of_bad_of_four ha hxs hn hsub hw hbound hm haout
    ((outsideThree_testBit a.val_lt).trans (decide_eq_true ha3))

end Mod330.AtLeastFourTail

#print axioms Mod330.AtLeastFourTail.firstOutside_of_bad
