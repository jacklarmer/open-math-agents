import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t52_458 : first nonunit462 3 52 458 = true := by decide +kernel

private theorem t52_456 : first nonunit462 3 52 456 = true := by decide +kernel

private theorem t52_454 : first nonunit462 3 52 454 = true := by decide +kernel

private theorem t52_451 : first nonunit462 3 52 451 = true := by decide +kernel

private theorem t52_450 : first nonunit462 3 52 450 = true := by decide +kernel

private theorem t52_444 : first nonunit462 3 52 444 = true := by decide +kernel

private theorem t52_438 : first nonunit462 3 52 438 = true := by decide +kernel

private theorem t52_432 : first nonunit462 3 52 432 = true := by decide +kernel

private theorem t52_430 : first nonunit462 3 52 430 = true := by decide +kernel

private theorem t52_427 : first nonunit462 3 52 427 = true := by decide +kernel

private theorem t52_426 : first nonunit462 3 52 426 = true := by decide +kernel

private theorem t52_423 : first nonunit462 3 52 423 = true := by decide +kernel

private theorem t52_420 : first nonunit462 3 52 420 = true := by decide +kernel

private theorem t52_414 : first nonunit462 3 52 414 = true := by decide +kernel

private theorem t52_408 : first nonunit462 3 52 408 = true := by decide +kernel

theorem tail52 : ((Check.members 462 (pool nonunit462 3 52)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 52) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 52)).filter (fun x => 405 ≤ x) = [458, 456, 454, 451, 450, 444, 438, 432, 430, 427, 426, 423, 420, 414, 408] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t52_458, t52_456, t52_454, t52_451, t52_450, t52_444, t52_438, t52_432, t52_430, t52_427, t52_426, t52_423, t52_420, t52_414, t52_408, Bool.and_true]
#print axioms tail52
end Mod462.Triples.Tails
