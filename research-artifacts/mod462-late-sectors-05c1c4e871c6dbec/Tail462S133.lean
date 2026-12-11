import TripleSearch462

namespace Mod462.Triples.Tails
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false


private theorem t133_455 : first nonunit462 3 133 455 = true := by decide +kernel

private theorem t133_454 : first nonunit462 3 133 454 = true := by decide +kernel

private theorem t133_453 : first nonunit462 3 133 453 = true := by decide +kernel

private theorem t133_451 : first nonunit462 3 133 451 = true := by decide +kernel

private theorem t133_447 : first nonunit462 3 133 447 = true := by decide +kernel

private theorem t133_441 : first nonunit462 3 133 441 = true := by decide +kernel

private theorem t133_435 : first nonunit462 3 133 435 = true := by decide +kernel

private theorem t133_430 : first nonunit462 3 133 430 = true := by decide +kernel

private theorem t133_429 : first nonunit462 3 133 429 = true := by decide +kernel

private theorem t133_427 : first nonunit462 3 133 427 = true := by decide +kernel

private theorem t133_423 : first nonunit462 3 133 423 = true := by decide +kernel

private theorem t133_420 : first nonunit462 3 133 420 = true := by decide +kernel

private theorem t133_417 : first nonunit462 3 133 417 = true := by decide +kernel

private theorem t133_413 : first nonunit462 3 133 413 = true := by decide +kernel

private theorem t133_411 : first nonunit462 3 133 411 = true := by decide +kernel

private theorem t133_408 : first nonunit462 3 133 408 = true := by decide +kernel

private theorem t133_407 : first nonunit462 3 133 407 = true := by decide +kernel

private theorem t133_405 : first nonunit462 3 133 405 = true := by decide +kernel

theorem tail133 : ((Check.members 462 (pool nonunit462 3 133)).filter (fun x => 405 ≤ x)).all (first nonunit462 3 133) = true := by
  have pool_eq : (Check.members 462 (pool nonunit462 3 133)).filter (fun x => 405 ≤ x) = [455, 454, 453, 451, 447, 441, 435, 430, 429, 427, 423, 420, 417, 413, 411, 408, 407, 405] := by decide +kernel
  rw [pool_eq]
  simp only [List.all_cons, List.all_nil, t133_455, t133_454, t133_453, t133_451, t133_447, t133_441, t133_435, t133_430, t133_429, t133_427, t133_423, t133_420, t133_417, t133_413, t133_411, t133_408, t133_407, t133_405, Bool.and_true]
#print axioms tail133
end Mod462.Triples.Tails
