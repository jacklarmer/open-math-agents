import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t49_456 : first nonunit462 3 49 456 = true := by decide +kernel

private theorem t49_455 : first nonunit462 3 49 455 = true := by decide +kernel

private theorem t49_454 : first nonunit462 3 49 454 = true := by decide +kernel

private theorem t49_453 : first nonunit462 3 49 453 = true := by decide +kernel

private theorem t49_451 : first nonunit462 3 49 451 = true := by decide +kernel

private theorem t49_447 : first nonunit462 3 49 447 = true := by decide +kernel

private theorem t49_441 : first nonunit462 3 49 441 = true := by decide +kernel

private theorem t49_435 : first nonunit462 3 49 435 = true := by decide +kernel

private theorem t49_430 : first nonunit462 3 49 430 = true := by decide +kernel

private theorem t49_429 : first nonunit462 3 49 429 = true := by decide +kernel

private theorem t49_427 : first nonunit462 3 49 427 = true := by decide +kernel

private theorem t49_423 : first nonunit462 3 49 423 = true := by decide +kernel

private theorem t49_420 : first nonunit462 3 49 420 = true := by decide +kernel

private theorem t49_417 : first nonunit462 3 49 417 = true := by decide +kernel

private theorem t49_411 : first nonunit462 3 49 411 = true := by decide +kernel

private theorem t49_407 : first nonunit462 3 49 407 = true := by decide +kernel

private theorem t49_405 : first nonunit462 3 49 405 = true := by decide +kernel

theorem tail49 : ((Check.members 462 (pool nonunit462 3 49)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 49) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 49)).filter (fun x => 405 ≤ x) = [456, 455, 454, 453, 451, 447, 441, 435, 430, 429, 427, 423, 420, 417, 411, 407, 405] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t49_456, t49_455, t49_454, t49_453, t49_451, t49_447, t49_441, t49_435, t49_430, t49_429, t49_427, t49_423, t49_420, t49_417, t49_411, t49_407, t49_405, Bool.and_true]
#print axioms tail49
end Mod462.Triples.Tails
