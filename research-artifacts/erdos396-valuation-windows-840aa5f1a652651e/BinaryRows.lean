import Mathlib.Data.Nat.Choose.Factorization

namespace Erdos396.BinaryRows

/-- Sum of the binary digits. -/
def weight (n : ℕ) : ℕ := ((2 : ℕ).digits n).sum

theorem weight_row {h a : ℕ} (ha : a < 2 ^ h) (q : ℕ) :
    weight (a + 2 ^ h * q) = weight a + weight q := by
  cases q with
  | zero => simp [weight]
  | succ q =>
    have hd := (Nat.digits_length_le_iff (b := 2) (k := h) (by decide) a).2 ha
    let t := h - ((2 : ℕ).digits a).length
    have he : ((2 : ℕ).digits a).length + t = h := by dsimp [t]; omega
    have hs := Nat.digits_append_zeroes_append_digits (b := 2) (k := t)
      (m := q + 1) (n := a) (by decide) (by omega)
    rw [he] at hs
    change ((2 : ℕ).digits (a + 2 ^ h * (q + 1))).sum = _
    rw [← hs]
    simp [weight]

private theorem factorial_balance (n : ℕ) : n.factorial.factorization 2 + weight n = n := by
  have h := Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  have hle := Nat.digit_sum_le 2 n
  change n.factorial.factorization 2 + ((2 : ℕ).digits n).sum = n
  simp only [Nat.reduceSub, one_mul] at h
  omega

/-- A single binary carry out of a run of trailing ones changes the digit sum by its length. -/
theorem successor_balance (q : ℕ) :
    weight (q + 1) + (q + 1).factorization 2 = weight q + 1 := by
  have h := factorial_balance (q + 1)
  rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero q)] at h
  simp only [Finsupp.add_apply] at h
  have := factorial_balance q
  omega

theorem falling_balance {n m : ℕ} (hm : m ≤ n) :
    (n.descFactorial m).factorization 2 + weight n = m + weight (n - m) := by
  have h := factorial_balance n
  rw [← Nat.factorial_mul_descFactorial hm, Nat.factorization_mul (Nat.factorial_ne_zero _)
    (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hm))] at h
  simp only [Finsupp.add_apply] at h
  have := factorial_balance (n - m)
  omega

theorem central_balance (n : ℕ) : n.centralBinom.factorization 2 = weight n := by
  have hm : n ≤ 2*n := by omega
  have he := Nat.choose_mul_factorial_mul_factorial hm
  rw [show 2*n-n=n by omega, ← Nat.centralBinom_eq_two_mul_choose] at he
  have h := factorial_balance (2*n)
  rw [← he, Nat.factorization_mul (Nat.mul_ne_zero (Nat.centralBinom_pos n).ne' (Nat.factorial_ne_zero n))
    (Nat.factorial_ne_zero n), Nat.factorization_mul (Nat.centralBinom_pos n).ne' (Nat.factorial_ne_zero n)] at h
  simp only [Finsupp.add_apply] at h
  have hw := weight_row (h := 1) (a := 0) (by decide) n
  simp [weight] at hw
  change ((2 : ℕ).digits (2*n)).sum = ((2 : ℕ).digits n).sum at hw
  change weight (2*n) = weight n at hw
  have := factorial_balance n
  omega

/-- Strict failure of the binary divisibility test when subtraction stays in the low digits. -/
theorem no_borrow {h a m : ℕ} (ha : a < 2 ^ h) (hm : m ≤ a) (q : ℕ) :
    let n := a + 2^h * q
    n.centralBinom.factorization 2 < (n.descFactorial m).factorization 2 ↔
      weight q + 2 * weight a < m + weight (a-m) := by
  dsimp only
  let n := a + 2^h*q
  have hn : m ≤ n := by dsimp [n]; omega
  have hh := falling_balance hn
  have he : n-m = a-m+2^h*q := by dsimp [n]; omega
  rw [he, weight_row (a := a-m) (by omega)] at hh
  change (n.descFactorial m).factorization 2 + weight (a + 2^h*q) = _ at hh
  rw [weight_row ha] at hh
  dsimp only [n] at hh
  rw [central_balance, weight_row ha]
  omega

/-- Strict failure of the binary divisibility test after borrowing from the high digits. -/
theorem borrow {h a m : ℕ} (ha : a < m) (hm : m ≤ 2^h) (q : ℕ) :
    let n := a + 2^h * (q+1)
    n.centralBinom.factorization 2 < (n.descFactorial m).factorization 2 ↔
      weight (q+1) + 2 * weight a + 1 <
        m + weight (2^h+a-m) + (q+1).factorization 2 := by
  dsimp only
  let n := a + 2^h*(q+1)
  have hn : m ≤ n := by dsimp [n]; rw [Nat.mul_succ]; omega
  have hrow : a < 2^h := by omega
  have hh := falling_balance hn
  have he : n-m = (2^h+a-m) + 2^h*q := by dsimp [n]; rw [Nat.mul_succ]; omega
  rw [he, weight_row (a := 2^h+a-m) (by omega)] at hh
  change (n.descFactorial m).factorization 2 + weight (a + 2^h*(q+1)) = _ at hh
  rw [weight_row hrow] at hh
  dsimp only [n] at hh
  have := successor_balance q
  rw [central_balance, weight_row hrow]
  omega

#print axioms no_borrow
#print axioms borrow
end Erdos396.BinaryRows
