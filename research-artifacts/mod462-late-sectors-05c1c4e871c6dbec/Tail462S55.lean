import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t55_455 : first nonunit462 3 55 455 = true := by decide +kernel

private theorem t55_454 : first nonunit462 3 55 454 = true := by decide +kernel

private theorem t55_453 : first nonunit462 3 55 453 = true := by decide +kernel

private theorem t55_451 : first nonunit462 3 55 451 = true := by decide +kernel

private theorem t55_447 : first nonunit462 3 55 447 = true := by decide +kernel

private theorem t55_441 : first nonunit462 3 55 441 = true := by decide +kernel

private theorem t55_435 : first nonunit462 3 55 435 = true := by decide +kernel

private theorem t55_430 : first nonunit462 3 55 430 = true := by decide +kernel

private theorem t55_429 : first nonunit462 3 55 429 = true := by decide +kernel

private theorem t55_427 : first nonunit462 3 55 427 = true := by decide +kernel

private theorem t55_426 : first nonunit462 3 55 426 = true := by decide +kernel

private theorem t55_423 : first nonunit462 3 55 423 = true := by decide +kernel

private theorem t55_417 : first nonunit462 3 55 417 = true := by decide +kernel

private theorem t55_411 : first nonunit462 3 55 411 = true := by decide +kernel

private theorem t55_405 : first nonunit462 3 55 405 = true := by decide +kernel

theorem tail55 : ((Check.members 462 (pool nonunit462 3 55)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 55) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 55)).filter (fun x => 405 ≤ x) = [455, 454, 453, 451, 447, 441, 435, 430, 429, 427, 426, 423, 417, 411, 405] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t55_455, t55_454, t55_453, t55_451, t55_447, t55_441, t55_435, t55_430, t55_429, t55_427, t55_426, t55_423, t55_417, t55_411, t55_405, Bool.and_true]
#print axioms tail55
end Mod462.Triples.Tails
