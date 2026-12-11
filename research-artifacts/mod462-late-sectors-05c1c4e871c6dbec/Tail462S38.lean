import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t38_458 : first nonunit462 3 38 458 = true := by decide +kernel

private theorem t38_456 : first nonunit462 3 38 456 = true := by decide +kernel

private theorem t38_455 : first nonunit462 3 38 455 = true := by decide +kernel

private theorem t38_454 : first nonunit462 3 38 454 = true := by decide +kernel

private theorem t38_451 : first nonunit462 3 38 451 = true := by decide +kernel

private theorem t38_450 : first nonunit462 3 38 450 = true := by decide +kernel

private theorem t38_444 : first nonunit462 3 38 444 = true := by decide +kernel

private theorem t38_438 : first nonunit462 3 38 438 = true := by decide +kernel

private theorem t38_432 : first nonunit462 3 38 432 = true := by decide +kernel

private theorem t38_426 : first nonunit462 3 38 426 = true := by decide +kernel

private theorem t38_423 : first nonunit462 3 38 423 = true := by decide +kernel

private theorem t38_420 : first nonunit462 3 38 420 = true := by decide +kernel

private theorem t38_416 : first nonunit462 3 38 416 = true := by decide +kernel

private theorem t38_414 : first nonunit462 3 38 414 = true := by decide +kernel

private theorem t38_413 : first nonunit462 3 38 413 = true := by decide +kernel

private theorem t38_410 : first nonunit462 3 38 410 = true := by decide +kernel

private theorem t38_408 : first nonunit462 3 38 408 = true := by decide +kernel

private theorem t38_407 : first nonunit462 3 38 407 = true := by decide +kernel

theorem tail38 : ((Check.members 462 (pool nonunit462 3 38)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 38) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 38)).filter (fun x => 405 ≤ x) = [458, 456, 455, 454, 451, 450, 444, 438, 432, 426, 423, 420, 416, 414, 413, 410, 408, 407] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t38_458, t38_456, t38_455, t38_454, t38_451, t38_450, t38_444, t38_438, t38_432, t38_426, t38_423, t38_420, t38_416, t38_414, t38_413, t38_410, t38_408, t38_407, Bool.and_true]
#print axioms tail38
end Mod462.Triples.Tails
