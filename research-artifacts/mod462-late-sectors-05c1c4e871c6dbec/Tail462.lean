import Tail462S7
import Tail462S10
import Tail462S11
import Tail462S14
import Tail462S35
import Tail462S38
import Tail462S49
import Tail462S52
import Tail462S55
import Tail462S58
import Tail462S77
import Tail462S91
import Tail462S94
import Tail462S121
import Tail462S124
import Tail462S133
import Tail462S136
import TripleReduction462
namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem all_late_sectors :
    Mod462.Direct.seeds.all (fun b => ((Check.members 462 (pool nonunit462 3 b)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 b)) = true := by
  simp only [Mod462.Direct.seeds,List.all_cons,List.all_nil,tail7, tail10, tail11, tail14, tail35, tail38, tail49, tail52, tail55, tail58, tail77, tail91, tail94, tail121, tail124, tail133, tail136, Bool.and_true]

/-- Count the full first-choice pools and the certified tails across the seventeen seeds. -/
theorem sector_counts :
    ((Mod462.Direct.seeds.map fun b => (Check.members 462 (pool nonunit462 3 b)).length).sum = 2397) ∧
    ((Mod462.Direct.seeds.map fun b => ((Check.members 462 (pool nonunit462 3 b)).filter (fun x => 405 ≤ x)).length).sum = 296) := by
  decide +kernel

/-- The previously open finite equality now only requires first extras below 405. -/
theorem gcd_three_of_early
    (h : Mod462.Direct.seeds.all (fun b => ((Check.members 462 (pool nonunit462 3 b)).filter (fun x => x < 405)).all (first nonunit462 3 b)) = true) :
    Mod462.Direct.checkGcdThree = true := by
  apply List.all_eq_true.mpr
  intro b hb
  apply verify_of_first
  intro x hx
  by_cases he : x < 405
  · have early := List.all_eq_true.mp h b hb
    exact List.all_eq_true.mp early x (List.mem_filter.mpr ⟨hx,decide_eq_true he⟩)
  · have late := List.all_eq_true.mp all_late_sectors b hb
    exact List.all_eq_true.mp late x (List.mem_filter.mpr ⟨hx,decide_eq_true (Nat.le_of_not_gt he)⟩)

theorem collision_of_early
    (h : Mod462.Direct.seeds.all (fun b => ((Check.members 462 (pool nonunit462 3 b)).filter (fun x => x < 405)).all (first nonunit462 3 b)) = true)
    {A : Finset V} (hc : A.card = 9) (hn : Mod462.Direct.NonunitPairs A) {a b : V}
    (ha : a ∈ A) (hb : b ∈ A) (hg : (b - a).val.gcd 462 = 3) : Collision A :=
  Mod462.Direct.collision_of_checked (gcd_three_of_early h) hc hn ha hb hg

#print axioms all_late_sectors
#print axioms sector_counts
#print axioms gcd_three_of_early
#print axioms collision_of_early
end Mod462.Triples.Tails
