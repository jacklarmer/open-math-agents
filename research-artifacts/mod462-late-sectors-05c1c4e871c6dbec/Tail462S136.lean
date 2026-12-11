import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t136_458 : first nonunit462 3 136 458 = true := by decide +kernel

private theorem t136_456 : first nonunit462 3 136 456 = true := by decide +kernel

private theorem t136_455 : first nonunit462 3 136 455 = true := by decide +kernel

private theorem t136_454 : first nonunit462 3 136 454 = true := by decide +kernel

private theorem t136_451 : first nonunit462 3 136 451 = true := by decide +kernel

private theorem t136_450 : first nonunit462 3 136 450 = true := by decide +kernel

private theorem t136_444 : first nonunit462 3 136 444 = true := by decide +kernel

private theorem t136_438 : first nonunit462 3 136 438 = true := by decide +kernel

private theorem t136_432 : first nonunit462 3 136 432 = true := by decide +kernel

private theorem t136_430 : first nonunit462 3 136 430 = true := by decide +kernel

private theorem t136_427 : first nonunit462 3 136 427 = true := by decide +kernel

private theorem t136_426 : first nonunit462 3 136 426 = true := by decide +kernel

private theorem t136_423 : first nonunit462 3 136 423 = true := by decide +kernel

private theorem t136_420 : first nonunit462 3 136 420 = true := by decide +kernel

private theorem t136_416 : first nonunit462 3 136 416 = true := by decide +kernel

private theorem t136_414 : first nonunit462 3 136 414 = true := by decide +kernel

private theorem t136_411 : first nonunit462 3 136 411 = true := by decide +kernel

private theorem t136_410 : first nonunit462 3 136 410 = true := by decide +kernel

private theorem t136_408 : first nonunit462 3 136 408 = true := by decide +kernel

theorem tail136 : ((Check.members 462 (pool nonunit462 3 136)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 136) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 136)).filter (fun x => 405 ≤ x) = [458, 456, 455, 454, 451, 450, 444, 438, 432, 430, 427, 426, 423, 420, 416, 414, 411, 410, 408] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t136_458, t136_456, t136_455, t136_454, t136_451, t136_450, t136_444, t136_438, t136_432, t136_430, t136_427, t136_426, t136_423, t136_420, t136_416, t136_414, t136_411, t136_410, t136_408, Bool.and_true]
#print axioms tail136
end Mod462.Triples.Tails
