import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t14_458 : first nonunit462 3 14 458 = true := by decide +kernel

private theorem t14_456 : first nonunit462 3 14 456 = true := by decide +kernel

private theorem t14_455 : first nonunit462 3 14 455 = true := by decide +kernel

private theorem t14_450 : first nonunit462 3 14 450 = true := by decide +kernel

private theorem t14_444 : first nonunit462 3 14 444 = true := by decide +kernel

private theorem t14_441 : first nonunit462 3 14 441 = true := by decide +kernel

private theorem t14_438 : first nonunit462 3 14 438 = true := by decide +kernel

private theorem t14_432 : first nonunit462 3 14 432 = true := by decide +kernel

private theorem t14_430 : first nonunit462 3 14 430 = true := by decide +kernel

private theorem t14_427 : first nonunit462 3 14 427 = true := by decide +kernel

private theorem t14_426 : first nonunit462 3 14 426 = true := by decide +kernel

private theorem t14_420 : first nonunit462 3 14 420 = true := by decide +kernel

private theorem t14_416 : first nonunit462 3 14 416 = true := by decide +kernel

private theorem t14_414 : first nonunit462 3 14 414 = true := by decide +kernel

private theorem t14_413 : first nonunit462 3 14 413 = true := by decide +kernel

private theorem t14_410 : first nonunit462 3 14 410 = true := by decide +kernel

private theorem t14_408 : first nonunit462 3 14 408 = true := by decide +kernel

private theorem t14_407 : first nonunit462 3 14 407 = true := by decide +kernel

theorem tail14 : ((Check.members 462 (pool nonunit462 3 14)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 14) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 14)).filter (fun x => 405 ≤ x) = [458, 456, 455, 450, 444, 441, 438, 432, 430, 427, 426, 420, 416, 414, 413, 410, 408, 407] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t14_458, t14_456, t14_455, t14_450, t14_444, t14_441, t14_438, t14_432, t14_430, t14_427, t14_426, t14_420, t14_416, t14_414, t14_413, t14_410, t14_408, t14_407, Bool.and_true]
#print axioms tail14
end Mod462.Triples.Tails
