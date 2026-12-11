import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t91_455 : first nonunit462 3 91 455 = true := by decide +kernel

private theorem t91_454 : first nonunit462 3 91 454 = true := by decide +kernel

private theorem t91_453 : first nonunit462 3 91 453 = true := by decide +kernel

private theorem t91_451 : first nonunit462 3 91 451 = true := by decide +kernel

private theorem t91_447 : first nonunit462 3 91 447 = true := by decide +kernel

private theorem t91_441 : first nonunit462 3 91 441 = true := by decide +kernel

private theorem t91_435 : first nonunit462 3 91 435 = true := by decide +kernel

private theorem t91_432 : first nonunit462 3 91 432 = true := by decide +kernel

private theorem t91_430 : first nonunit462 3 91 430 = true := by decide +kernel

private theorem t91_429 : first nonunit462 3 91 429 = true := by decide +kernel

private theorem t91_427 : first nonunit462 3 91 427 = true := by decide +kernel

private theorem t91_423 : first nonunit462 3 91 423 = true := by decide +kernel

private theorem t91_420 : first nonunit462 3 91 420 = true := by decide +kernel

private theorem t91_417 : first nonunit462 3 91 417 = true := by decide +kernel

private theorem t91_413 : first nonunit462 3 91 413 = true := by decide +kernel

private theorem t91_411 : first nonunit462 3 91 411 = true := by decide +kernel

private theorem t91_410 : first nonunit462 3 91 410 = true := by decide +kernel

private theorem t91_407 : first nonunit462 3 91 407 = true := by decide +kernel

private theorem t91_405 : first nonunit462 3 91 405 = true := by decide +kernel

theorem tail91 : ((Check.members 462 (pool nonunit462 3 91)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 91) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 91)).filter (fun x => 405 ≤ x) = [455, 454, 453, 451, 447, 441, 435, 432, 430, 429, 427, 423, 420, 417, 413, 411, 410, 407, 405] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t91_455, t91_454, t91_453, t91_451, t91_447, t91_441, t91_435, t91_432, t91_430, t91_429, t91_427, t91_423, t91_420, t91_417, t91_413, t91_411, t91_410, t91_407, t91_405, Bool.and_true]
#print axioms tail91
end Mod462.Triples.Tails
