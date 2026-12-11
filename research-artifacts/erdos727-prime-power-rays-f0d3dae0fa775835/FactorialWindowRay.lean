import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-! A prime-power obstruction to squared factorial windows on geometric progressions.
The central-binomial formulation for Erdős 727 is credited to @Katsurado.
The carry count uses Mathlib's Kummer theorem. -/

namespace FactorialWindowRay

open Finset

def Window (n k : ℕ) : Prop := (n+k).factorial ^ 2 ∣ (2*n).factorial

theorem window_iff {n k : ℕ} :
    Window n k ↔ ((n+1).ascFactorial k)^2 ∣ n.centralBinom := by
  have split : (2*n).factorial = n.factorial^2 * n.centralBinom := by
    have eq := Nat.add_choose_mul_factorial_mul_factorial n n
    rw [Nat.centralBinom, two_mul, ← eq]
    ring
  rw [Window, split, ← Nat.factorial_mul_ascFactorial n k, mul_pow]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by positivity), Nat.mul_dvd_mul_left _⟩

/-- The first a digit levels carry nothing when p^a divides n. -/
theorem missing_carries {n p a : ℕ} (hn : 0 < n) (hp : p.Prime) (divides : p^a ∣ n) :
    a + n.centralBinom.factorization p ≤ Nat.log p (2*n) := by
  let L := Nat.log p (2*n)
  have ha : a ≤ L := Nat.le_log_of_pow_le hp.one_lt
    ((Nat.le_of_dvd hn divides).trans (by omega : n ≤ 2*n))
  have count : n.centralBinom.factorization p =
      ((Ico 1 (L+1)).filter (fun i => p^i ≤ n % p^i + n % p^i)).card := by
    simpa [Nat.centralBinom, L, two_mul] using Nat.factorization_choose' (n:=n) (k:=n)
      (b:=Nat.log p (n+n)+1) hp (Nat.lt_succ_self _)
  have sub : (Ico 1 (L+1)).filter (fun i => p^i ≤ n % p^i + n % p^i) ⊆ Ico (a+1) (L+1) := by
    intro i hi
    obtain ⟨bound,carry⟩ := mem_filter.mp hi
    refine mem_Ico.mpr ⟨?_, (mem_Ico.mp bound).2⟩
    by_contra! tooLow
    have hi' : i ≤ a := by omega
    have zero := Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow p hi') divides)
    rw [zero, zero_add] at carry
    exact (Nat.not_le_of_lt (pow_pos hp.pos i)) carry
  have bound := card_le_card sub
  rw [Nat.card_Ico] at bound
  rw [count]
  change a + _ ≤ L
  omega

/-- For a qualifying window its prime-power divisor and the p-part of the
start jointly consume the available digit levels of 2n. -/
theorem prime_power_obstruction {n k p a b : ℕ} (hn : 0 < n) (hp : p.Prime)
    (window : Window n k) (start : p^a ∣ n) (factor : p^b ∣ (n+1).ascFactorial k) :
    p^(a+2*b) ≤ 2*n := by
  have div : p^(2*b) ∣ n.centralBinom := by
    rw [Nat.mul_comm 2 b, pow_mul]
    exact (pow_dvd_pow_of_dvd factor 2).trans (window_iff.mp window)
  have multiplicity := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp div
  exact Nat.pow_le_of_le_log (by omega) (by have := missing_carries hn hp start; omega)

/-- The obstruction survives at every point of a fixed geometric progression.
Any p-power divisor of k! gives a bound on its cofactor m alone. -/
theorem ray_obstruction {m k p a b : ℕ} (hm : 0 < m) (hp : p.Prime)
    (win : Window (p^a*m) k) (divides : p^b ∣ k.factorial) : p^(2*b) ≤ 2*m := by
  have h := prime_power_obstruction (Nat.mul_pos (pow_pos hp.pos _) hm) hp win
    (dvd_mul_right (p^a) m) (divides.trans (Nat.factorial_dvd_ascFactorial _ _))
  rw [pow_add, show 2*(p^a*m) = p^a*(2*m) by ring] at h
  exact Nat.le_of_mul_le_mul_left h (pow_pos hp.pos _)

private theorem factorial_balance (n p : ℕ) :
    n.centralBinom.factorization p + n.factorial.factorization p + n.factorial.factorization p =
      (2*n).factorial.factorization p := by
  have eq : n.centralBinom * n.factorial * n.factorial = (2*n).factorial := by
    simpa only [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← eq, Nat.factorization_mul (mul_ne_zero n.centralBinom_ne_zero n.factorial_ne_zero)
    n.factorial_ne_zero, Nat.factorization_mul n.centralBinom_ne_zero n.factorial_ne_zero]
  rfl

/-- Multiplying a central-binomial index by a power of p preserves its exact p-adic valuation. -/
theorem central_ray {p : ℕ} (hp : p.Prime) (m a : ℕ) :
    (p^a*m).centralBinom.factorization p = m.centralBinom.factorization p := by
  have step (t : ℕ) : (p*t).centralBinom.factorization p = t.centralBinom.factorization p := by
    have first := factorial_balance (p*t) p
    have other := factorial_balance t p
    rw [show 2*(p*t) = p*(2*t) by ring, Nat.factorization_factorial_mul hp,
      Nat.factorization_factorial_mul hp] at first
    omega
  induction a with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Nat.mul_assoc, step, ih]

/-- A fixed cofactor m must supply all 2b copies of p regardless of the exponent a. -/
theorem ray_divisibility {m k p a b : ℕ} (hp : p.Prime) (win : Window (p^a*m) k)
    (divides : p^b ∣ k.factorial) : p^(2*b) ∣ m.centralBinom := by
  have windowFactor := divides.trans (Nat.factorial_dvd_ascFactorial (p^a*m+1) k)
  have div : p^(2*b) ∣ (p^a*m).centralBinom := by
    rw [Nat.mul_comm 2 b, pow_mul]
    exact (pow_dvd_pow_of_dvd windowFactor 2).trans (window_iff.mp win)
  rwa [hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _), central_ray hp,
    ← hp.pow_dvd_iff_le_factorization m.centralBinom_ne_zero] at div

private theorem binary_lower (L : List ℕ) (digits : ∀ d ∈ L, d < 2) :
    2^L.sum ≤ Nat.ofDigits 2 L + 1 := by
  induction L with
  | nil => decide
  | cons d L ih =>
    have tail := ih (fun i hi => digits i (List.mem_cons_of_mem _ hi))
    have head := digits d List.mem_cons_self
    rw [List.sum_cons, Nat.ofDigits_cons, pow_add]
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> simp only [pow_zero, one_mul, pow_one] <;> omega

/-- Exact binary carry obstruction. The start needs at least 2b ones in base two. -/
theorem binary_ray {m k a b : ℕ} (win : Window (2^a*m) k)
    (divides : 2^b ∣ k.factorial) : 2*b ≤ (Nat.digits 2 m).sum ∧ 2^(2*b) ≤ m+1 := by
  have div := ray_divisibility Nat.prime_two win divides
  have exp := (Nat.prime_two.pow_dvd_iff_le_factorization m.centralBinom_ne_zero).mp div
  have left := factorial_balance m 2
  rw [Nat.factorization_factorial_mul Nat.prime_two] at left
  have legendre := Nat.sub_one_mul_factorization_factorial (n:=m) Nat.prime_two
  have ds : (Nat.digits 2 m).sum ≤ m := by
    simpa only [Nat.ofDigits_digits] using Nat.sum_le_ofDigits (Nat.digits 2 m) (by decide : 1 ≤ 2)
  have pop : 2*b ≤ (Nat.digits 2 m).sum := by omega
  refine ⟨pop, (Nat.pow_le_pow_right (by decide : 0 < 2) pop).trans ?_⟩
  simpa only [Nat.ofDigits_digits] using binary_lower (Nat.digits 2 m) (fun _ h => Nat.digits_lt_base (by decide) h)

theorem width_four {m a : ℕ} (win : Window (2^a*m) 4) : 63 ≤ m := by
  have bound := (binary_ray (b:=3) win (by decide)).2
  omega

theorem width_eight {m a : ℕ} (win : Window (2^a*m) 8) : 16383 ≤ m := by
  have bound := (binary_ray (b:=7) win (by decide)).2
  omega

end FactorialWindowRay

#print axioms FactorialWindowRay.window_iff
#print axioms FactorialWindowRay.missing_carries
#print axioms FactorialWindowRay.prime_power_obstruction
#print axioms FactorialWindowRay.ray_obstruction
#print axioms FactorialWindowRay.central_ray
#print axioms FactorialWindowRay.ray_divisibility
#print axioms FactorialWindowRay.binary_ray
#print axioms FactorialWindowRay.width_four
#print axioms FactorialWindowRay.width_eight
