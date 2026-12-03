import Candidate

example : ∀ k : ℕ, ∃ c : ℕ, 0 < c ∧
    ({n : ℕ | 0 < n ∧ n = c * n.divisors.card} : Set ℕ).ncard = k :=
  OMA.solution

example (k : ℕ) : {c : ℕ | 0 < c ∧
    ({n : ℕ | 0 < n ∧ n = c * n.divisors.card} : Set ℕ).ncard = k}.Infinite :=
  Mathoverflow467751.infinite_solutions_ncard_eq k

#print axioms Mathoverflow467751.infinite_solutions_ncard_eq
#print axioms Mathoverflow467751.mathoverflow_467751
#print axioms OMA.solution
