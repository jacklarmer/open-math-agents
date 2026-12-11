import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t121_455 : first nonunit462 3 121 455 = true := by decide +kernel

private theorem t121_454 : first nonunit462 3 121 454 = true := by decide +kernel

private theorem t121_453 : first nonunit462 3 121 453 = true := by decide +kernel

private theorem t121_451 : first nonunit462 3 121 451 = true := by decide +kernel

private theorem t121_450 : first nonunit462 3 121 450 = true := by decide +kernel

private theorem t121_447 : first nonunit462 3 121 447 = true := by decide +kernel

private theorem t121_441 : first nonunit462 3 121 441 = true := by decide +kernel

private theorem t121_435 : first nonunit462 3 121 435 = true := by decide +kernel

private theorem t121_430 : first nonunit462 3 121 430 = true := by decide +kernel

private theorem t121_429 : first nonunit462 3 121 429 = true := by decide +kernel

private theorem t121_427 : first nonunit462 3 121 427 = true := by decide +kernel

private theorem t121_423 : first nonunit462 3 121 423 = true := by decide +kernel

private theorem t121_417 : first nonunit462 3 121 417 = true := by decide +kernel

private theorem t121_413 : first nonunit462 3 121 413 = true := by decide +kernel

private theorem t121_411 : first nonunit462 3 121 411 = true := by decide +kernel

private theorem t121_408 : first nonunit462 3 121 408 = true := by decide +kernel

private theorem t121_407 : first nonunit462 3 121 407 = true := by decide +kernel

private theorem t121_405 : first nonunit462 3 121 405 = true := by decide +kernel

theorem tail121 : ((Check.members 462 (pool nonunit462 3 121)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 121) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 121)).filter (fun x => 405 ≤ x) = [455, 454, 453, 451, 450, 447, 441, 435, 430, 429, 427, 423, 417, 413, 411, 408, 407, 405] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t121_455, t121_454, t121_453, t121_451, t121_450, t121_447, t121_441, t121_435, t121_430, t121_429, t121_427, t121_423, t121_417, t121_413, t121_411, t121_408, t121_407, t121_405, Bool.and_true]
#print axioms tail121
end Mod462.Triples.Tails
