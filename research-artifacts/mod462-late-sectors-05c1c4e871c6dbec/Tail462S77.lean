import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t77_458 : first nonunit462 3 77 458 = true := by decide +kernel

private theorem t77_455 : first nonunit462 3 77 455 = true := by decide +kernel

private theorem t77_453 : first nonunit462 3 77 453 = true := by decide +kernel

private theorem t77_451 : first nonunit462 3 77 451 = true := by decide +kernel

private theorem t77_447 : first nonunit462 3 77 447 = true := by decide +kernel

private theorem t77_441 : first nonunit462 3 77 441 = true := by decide +kernel

private theorem t77_435 : first nonunit462 3 77 435 = true := by decide +kernel

private theorem t77_429 : first nonunit462 3 77 429 = true := by decide +kernel

private theorem t77_427 : first nonunit462 3 77 427 = true := by decide +kernel

private theorem t77_423 : first nonunit462 3 77 423 = true := by decide +kernel

private theorem t77_420 : first nonunit462 3 77 420 = true := by decide +kernel

private theorem t77_417 : first nonunit462 3 77 417 = true := by decide +kernel

private theorem t77_416 : first nonunit462 3 77 416 = true := by decide +kernel

private theorem t77_413 : first nonunit462 3 77 413 = true := by decide +kernel

private theorem t77_411 : first nonunit462 3 77 411 = true := by decide +kernel

private theorem t77_410 : first nonunit462 3 77 410 = true := by decide +kernel

private theorem t77_407 : first nonunit462 3 77 407 = true := by decide +kernel

private theorem t77_405 : first nonunit462 3 77 405 = true := by decide +kernel

theorem tail77 : ((Check.members 462 (pool nonunit462 3 77)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 77) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 77)).filter (fun x => 405 ≤ x) = [458, 455, 453, 451, 447, 441, 435, 429, 427, 423, 420, 417, 416, 413, 411, 410, 407, 405] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t77_458, t77_455, t77_453, t77_451, t77_447, t77_441, t77_435, t77_429, t77_427, t77_423, t77_420, t77_417, t77_416, t77_413, t77_411, t77_410, t77_407, t77_405, Bool.and_true]
#print axioms tail77
end Mod462.Triples.Tails
