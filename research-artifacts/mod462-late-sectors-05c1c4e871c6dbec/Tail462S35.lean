import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t35_458 : first nonunit462 3 35 458 = true := by decide +kernel

private theorem t35_455 : first nonunit462 3 35 455 = true := by decide +kernel

private theorem t35_453 : first nonunit462 3 35 453 = true := by decide +kernel

private theorem t35_451 : first nonunit462 3 35 451 = true := by decide +kernel

private theorem t35_447 : first nonunit462 3 35 447 = true := by decide +kernel

private theorem t35_441 : first nonunit462 3 35 441 = true := by decide +kernel

private theorem t35_435 : first nonunit462 3 35 435 = true := by decide +kernel

private theorem t35_429 : first nonunit462 3 35 429 = true := by decide +kernel

private theorem t35_423 : first nonunit462 3 35 423 = true := by decide +kernel

private theorem t35_420 : first nonunit462 3 35 420 = true := by decide +kernel

private theorem t35_417 : first nonunit462 3 35 417 = true := by decide +kernel

private theorem t35_416 : first nonunit462 3 35 416 = true := by decide +kernel

private theorem t35_413 : first nonunit462 3 35 413 = true := by decide +kernel

private theorem t35_411 : first nonunit462 3 35 411 = true := by decide +kernel

private theorem t35_410 : first nonunit462 3 35 410 = true := by decide +kernel

private theorem t35_407 : first nonunit462 3 35 407 = true := by decide +kernel

private theorem t35_405 : first nonunit462 3 35 405 = true := by decide +kernel

theorem tail35 : ((Check.members 462 (pool nonunit462 3 35)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 35) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 35)).filter (fun x => 405 ≤ x) = [458, 455, 453, 451, 447, 441, 435, 429, 423, 420, 417, 416, 413, 411, 410, 407, 405] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t35_458, t35_455, t35_453, t35_451, t35_447, t35_441, t35_435, t35_429, t35_423, t35_420, t35_417, t35_416, t35_413, t35_411, t35_410, t35_407, t35_405, Bool.and_true]
#print axioms tail35
end Mod462.Triples.Tails
