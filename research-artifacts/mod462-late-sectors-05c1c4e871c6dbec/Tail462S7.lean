import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t7_454 : first nonunit462 3 7 454 = true := by decide +kernel

private theorem t7_453 : first nonunit462 3 7 453 = true := by decide +kernel

private theorem t7_451 : first nonunit462 3 7 451 = true := by decide +kernel

private theorem t7_447 : first nonunit462 3 7 447 = true := by decide +kernel

private theorem t7_441 : first nonunit462 3 7 441 = true := by decide +kernel

private theorem t7_435 : first nonunit462 3 7 435 = true := by decide +kernel

private theorem t7_430 : first nonunit462 3 7 430 = true := by decide +kernel

private theorem t7_429 : first nonunit462 3 7 429 = true := by decide +kernel

private theorem t7_427 : first nonunit462 3 7 427 = true := by decide +kernel

private theorem t7_423 : first nonunit462 3 7 423 = true := by decide +kernel

private theorem t7_420 : first nonunit462 3 7 420 = true := by decide +kernel

private theorem t7_417 : first nonunit462 3 7 417 = true := by decide +kernel

private theorem t7_414 : first nonunit462 3 7 414 = true := by decide +kernel

private theorem t7_413 : first nonunit462 3 7 413 = true := by decide +kernel

private theorem t7_411 : first nonunit462 3 7 411 = true := by decide +kernel

private theorem t7_407 : first nonunit462 3 7 407 = true := by decide +kernel

private theorem t7_405 : first nonunit462 3 7 405 = true := by decide +kernel

theorem tail7 : ((Check.members 462 (pool nonunit462 3 7)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 7) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 7)).filter (fun x => 405 ≤ x) = [454, 453, 451, 447, 441, 435, 430, 429, 427, 423, 420, 417, 414, 413, 411, 407, 405] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t7_454, t7_453, t7_451, t7_447, t7_441, t7_435, t7_430, t7_429, t7_427, t7_423, t7_420, t7_417, t7_414, t7_413, t7_411, t7_407, t7_405, Bool.and_true]
#print axioms tail7
end Mod462.Triples.Tails
