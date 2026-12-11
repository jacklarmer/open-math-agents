import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t11_458 : first nonunit462 3 11 458 = true := by decide +kernel

private theorem t11_455 : first nonunit462 3 11 455 = true := by decide +kernel

private theorem t11_453 : first nonunit462 3 11 453 = true := by decide +kernel

private theorem t11_447 : first nonunit462 3 11 447 = true := by decide +kernel

private theorem t11_441 : first nonunit462 3 11 441 = true := by decide +kernel

private theorem t11_438 : first nonunit462 3 11 438 = true := by decide +kernel

private theorem t11_435 : first nonunit462 3 11 435 = true := by decide +kernel

private theorem t11_429 : first nonunit462 3 11 429 = true := by decide +kernel

private theorem t11_427 : first nonunit462 3 11 427 = true := by decide +kernel

private theorem t11_423 : first nonunit462 3 11 423 = true := by decide +kernel

private theorem t11_417 : first nonunit462 3 11 417 = true := by decide +kernel

private theorem t11_416 : first nonunit462 3 11 416 = true := by decide +kernel

private theorem t11_413 : first nonunit462 3 11 413 = true := by decide +kernel

private theorem t11_411 : first nonunit462 3 11 411 = true := by decide +kernel

private theorem t11_410 : first nonunit462 3 11 410 = true := by decide +kernel

private theorem t11_407 : first nonunit462 3 11 407 = true := by decide +kernel

private theorem t11_405 : first nonunit462 3 11 405 = true := by decide +kernel

theorem tail11 : ((Check.members 462 (pool nonunit462 3 11)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 11) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 11)).filter (fun x => 405 ≤ x) = [458, 455, 453, 447, 441, 438, 435, 429, 427, 423, 417, 416, 413, 411, 410, 407, 405] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t11_458, t11_455, t11_453, t11_447, t11_441, t11_438, t11_435, t11_429, t11_427, t11_423, t11_417, t11_416, t11_413, t11_411, t11_410, t11_407, t11_405, Bool.and_true]
#print axioms tail11
end Mod462.Triples.Tails
