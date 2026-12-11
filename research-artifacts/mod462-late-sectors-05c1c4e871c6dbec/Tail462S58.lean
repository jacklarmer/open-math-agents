import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t58_458 : first nonunit462 3 58 458 = true := by decide +kernel

private theorem t58_456 : first nonunit462 3 58 456 = true := by decide +kernel

private theorem t58_454 : first nonunit462 3 58 454 = true := by decide +kernel

private theorem t58_451 : first nonunit462 3 58 451 = true := by decide +kernel

private theorem t58_450 : first nonunit462 3 58 450 = true := by decide +kernel

private theorem t58_444 : first nonunit462 3 58 444 = true := by decide +kernel

private theorem t58_438 : first nonunit462 3 58 438 = true := by decide +kernel

private theorem t58_432 : first nonunit462 3 58 432 = true := by decide +kernel

private theorem t58_430 : first nonunit462 3 58 430 = true := by decide +kernel

private theorem t58_429 : first nonunit462 3 58 429 = true := by decide +kernel

private theorem t58_427 : first nonunit462 3 58 427 = true := by decide +kernel

private theorem t58_426 : first nonunit462 3 58 426 = true := by decide +kernel

private theorem t58_420 : first nonunit462 3 58 420 = true := by decide +kernel

private theorem t58_416 : first nonunit462 3 58 416 = true := by decide +kernel

private theorem t58_414 : first nonunit462 3 58 414 = true := by decide +kernel

private theorem t58_408 : first nonunit462 3 58 408 = true := by decide +kernel

theorem tail58 : ((Check.members 462 (pool nonunit462 3 58)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 58) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 58)).filter (fun x => 405 ≤ x) = [458, 456, 454, 451, 450, 444, 438, 432, 430, 429, 427, 426, 420, 416, 414, 408] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t58_458, t58_456, t58_454, t58_451, t58_450, t58_444, t58_438, t58_432, t58_430, t58_429, t58_427, t58_426, t58_420, t58_416, t58_414, t58_408, Bool.and_true]
#print axioms tail58
end Mod462.Triples.Tails
