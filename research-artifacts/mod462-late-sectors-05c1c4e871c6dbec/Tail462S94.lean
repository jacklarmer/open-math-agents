import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t94_458 : first nonunit462 3 94 458 = true := by decide +kernel

private theorem t94_456 : first nonunit462 3 94 456 = true := by decide +kernel

private theorem t94_454 : first nonunit462 3 94 454 = true := by decide +kernel

private theorem t94_451 : first nonunit462 3 94 451 = true := by decide +kernel

private theorem t94_450 : first nonunit462 3 94 450 = true := by decide +kernel

private theorem t94_444 : first nonunit462 3 94 444 = true := by decide +kernel

private theorem t94_438 : first nonunit462 3 94 438 = true := by decide +kernel

private theorem t94_435 : first nonunit462 3 94 435 = true := by decide +kernel

private theorem t94_432 : first nonunit462 3 94 432 = true := by decide +kernel

private theorem t94_430 : first nonunit462 3 94 430 = true := by decide +kernel

private theorem t94_427 : first nonunit462 3 94 427 = true := by decide +kernel

private theorem t94_426 : first nonunit462 3 94 426 = true := by decide +kernel

private theorem t94_423 : first nonunit462 3 94 423 = true := by decide +kernel

private theorem t94_420 : first nonunit462 3 94 420 = true := by decide +kernel

private theorem t94_416 : first nonunit462 3 94 416 = true := by decide +kernel

private theorem t94_414 : first nonunit462 3 94 414 = true := by decide +kernel

private theorem t94_413 : first nonunit462 3 94 413 = true := by decide +kernel

private theorem t94_410 : first nonunit462 3 94 410 = true := by decide +kernel

private theorem t94_408 : first nonunit462 3 94 408 = true := by decide +kernel

theorem tail94 : ((Check.members 462 (pool nonunit462 3 94)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 94) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 94)).filter (fun x => 405 ≤ x) = [458, 456, 454, 451, 450, 444, 438, 435, 432, 430, 427, 426, 423, 420, 416, 414, 413, 410, 408] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t94_458, t94_456, t94_454, t94_451, t94_450, t94_444, t94_438, t94_435, t94_432, t94_430, t94_427, t94_426, t94_423, t94_420, t94_416, t94_414, t94_413, t94_410, t94_408, Bool.and_true]
#print axioms tail94
end Mod462.Triples.Tails
