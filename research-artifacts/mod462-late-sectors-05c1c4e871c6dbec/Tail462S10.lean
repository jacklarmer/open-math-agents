import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t10_456 : first nonunit462 3 10 456 = true := by decide +kernel

private theorem t10_454 : first nonunit462 3 10 454 = true := by decide +kernel

private theorem t10_451 : first nonunit462 3 10 451 = true := by decide +kernel

private theorem t10_450 : first nonunit462 3 10 450 = true := by decide +kernel

private theorem t10_444 : first nonunit462 3 10 444 = true := by decide +kernel

private theorem t10_438 : first nonunit462 3 10 438 = true := by decide +kernel

private theorem t10_432 : first nonunit462 3 10 432 = true := by decide +kernel

private theorem t10_430 : first nonunit462 3 10 430 = true := by decide +kernel

private theorem t10_427 : first nonunit462 3 10 427 = true := by decide +kernel

private theorem t10_426 : first nonunit462 3 10 426 = true := by decide +kernel

private theorem t10_423 : first nonunit462 3 10 423 = true := by decide +kernel

private theorem t10_420 : first nonunit462 3 10 420 = true := by decide +kernel

private theorem t10_417 : first nonunit462 3 10 417 = true := by decide +kernel

private theorem t10_416 : first nonunit462 3 10 416 = true := by decide +kernel

private theorem t10_414 : first nonunit462 3 10 414 = true := by decide +kernel

private theorem t10_410 : first nonunit462 3 10 410 = true := by decide +kernel

private theorem t10_408 : first nonunit462 3 10 408 = true := by decide +kernel

theorem tail10 : ((Check.members 462 (pool nonunit462 3 10)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 10) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 10)).filter (fun x => 405 ≤ x) = [456, 454, 451, 450, 444, 438, 432, 430, 427, 426, 423, 420, 417, 416, 414, 410, 408] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t10_456, t10_454, t10_451, t10_450, t10_444, t10_438, t10_432, t10_430, t10_427, t10_426, t10_423, t10_420, t10_417, t10_416, t10_414, t10_410, t10_408, Bool.and_true]
#print axioms tail10
end Mod462.Triples.Tails
