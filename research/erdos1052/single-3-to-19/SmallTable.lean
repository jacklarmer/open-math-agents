import Mathlib

/-! Finite and infinite-tail estimates for the bottom-up obstruction at core 3^19. -/
namespace E1052Leaf
open Finset

def fixed : Finset ℕ := {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}
def small : Finset ℕ := {47, 53, 71, 107, 127, 191, 383, 431, 647, 863, 971, 1151, 2591}

def factor (q : ℕ) : ℚ := ((q:ℚ) + 1) / q
def cap (q : ℕ) : ℚ := ((q:ℚ) + 1) / (q - 1)

def step : ℕ → ℕ
  | 47 | 107 | 127 | 647 => 6
  | 191 => 22
  | 863 => 10
  | 971 => 18
  | 2591 => 12
  | _ => 4

def smallCap (q : ℕ) : ℚ := factor q * cap (step q * q - 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem check_leaves : ∀ a : Fin 13, ∀ b : Fin 8,
    let q := 2 ^ a.val * 3 ^ b.val - 1
    q < 4096 → q.Prime → q ≠ 2 → q ≠ 3 → q ∉ fixed → q ≠ 17 → q ∈ small := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem check_steps : ∀ q ∈ small, ∀ t : Fin 23,
    0 < t.val → t.val % 2 = 0 → t.val < step q → ¬ (t.val * q - 1).Prime := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem numerical_gap :
    (4097/4096 : ℚ) * (1 + 1/3^19) *
      (∏ q ∈ fixed, factor q) * (∏ q ∈ small, smallCap q) * (2048/2047)^20 < 2 := by
  norm_num [fixed, small, smallCap, factor, cap, step]


end E1052Leaf
