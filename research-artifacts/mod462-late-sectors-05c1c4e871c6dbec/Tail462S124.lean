import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t124_458 : first nonunit462 3 124 458 = true := by decide +kernel

private theorem t124_456 : first nonunit462 3 124 456 = true := by decide +kernel

private theorem t124_454 : first nonunit462 3 124 454 = true := by decide +kernel

private theorem t124_453 : first nonunit462 3 124 453 = true := by decide +kernel

private theorem t124_451 : first nonunit462 3 124 451 = true := by decide +kernel

private theorem t124_450 : first nonunit462 3 124 450 = true := by decide +kernel

private theorem t124_444 : first nonunit462 3 124 444 = true := by decide +kernel

private theorem t124_438 : first nonunit462 3 124 438 = true := by decide +kernel

private theorem t124_432 : first nonunit462 3 124 432 = true := by decide +kernel

private theorem t124_430 : first nonunit462 3 124 430 = true := by decide +kernel

private theorem t124_427 : first nonunit462 3 124 427 = true := by decide +kernel

private theorem t124_426 : first nonunit462 3 124 426 = true := by decide +kernel

private theorem t124_420 : first nonunit462 3 124 420 = true := by decide +kernel

private theorem t124_416 : first nonunit462 3 124 416 = true := by decide +kernel

private theorem t124_414 : first nonunit462 3 124 414 = true := by decide +kernel

private theorem t124_411 : first nonunit462 3 124 411 = true := by decide +kernel

private theorem t124_410 : first nonunit462 3 124 410 = true := by decide +kernel

private theorem t124_408 : first nonunit462 3 124 408 = true := by decide +kernel

theorem tail124 : ((Check.members 462 (pool nonunit462 3 124)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 124) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 124)).filter (fun x => 405 ≤ x) = [458, 456, 454, 453, 451, 450, 444, 438, 432, 430, 427, 426, 420, 416, 414, 411, 410, 408] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t124_458, t124_456, t124_454, t124_453, t124_451, t124_450, t124_444, t124_438, t124_432, t124_430, t124_427, t124_426, t124_420, t124_416, t124_414, t124_411, t124_410, t124_408, Bool.and_true]
#print axioms tail124
end Mod462.Triples.Tails
