import Mathlib
import TauProduct

namespace TauSearch

private def weight (p : ℕ) : ℚ :=
  if p = 2 then 8 else if p = 3 then 3 else if p = 5 then 8/5 else if p = 7 then 8/7 else 1

private theorem weight_one_le (p : ℕ) : 1 ≤ weight p := by
  unfold weight
  split_ifs <;> norm_num

private theorem prime_factor_bound (p a : ℕ) (hp : p.Prime) :
    ((a:ℚ)+1)^3 ≤ weight p * (p:ℚ)^a := by
  have small (k : ℕ) (hk : k ≤ 3) : ((k:ℚ)+1)^3 ≤ weight p * (p:ℚ)^k := by
    by_cases h : p < 8
    · interval_cases p <;> interval_cases k <;> norm_num [weight] at *
    · have hp' : (8:ℚ) ≤ p := by exact_mod_cast (by omega : 8 ≤ p)
      have hw : weight p = 1 := by
        unfold weight
        rw [if_neg (show ¬p = 2 by omega), if_neg (show ¬p = 3 by omega),
          if_neg (show ¬p = 5 by omega), if_neg (show ¬p = 7 by omega)]
      have hbase : ((k:ℚ)+1)^3 ≤ (8:ℚ)^k := by interval_cases k <;> norm_num
      rw [hw, one_mul]
      exact hbase.trans (pow_le_pow_left₀ (by norm_num) hp' k)
  induction a with
  | zero => exact small _ (by decide)
  | succ a ih =>
    by_cases h : a < 3
    · exact small _ (by omega)
    have hs : (a+2)^3 ≤ 2*(a+1)^3 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ a)
      ring_nf
      omega
    have hstep : (a+2)^3 ≤ p*(a+1)^3 :=
      hs.trans (Nat.mul_le_mul_right _ hp.two_le)
    have hr : ((a:ℚ)+2)^3 ≤ (p:ℚ)*((a:ℚ)+1)^3 := by exact_mod_cast hstep
    push_cast
    calc
      ((a:ℚ)+1+1)^3 = ((a:ℚ)+2)^3 := by ring
      _ ≤ (p:ℚ)*((a:ℚ)+1)^3 := hr
      _ ≤ (p:ℚ)*(weight p * (p:ℚ)^a) := by gcongr
      _ = weight p * (p:ℚ)^(a+1) := by ring

private theorem product_weights (s : Finset ℕ) : ∏ p ∈ s, weight p ≤ 64 := by
  let b : Finset ℕ := {2,3,5,7}
  have h : (∏ p ∈ s ∩ b, weight p) = ∏ p ∈ s, weight p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hn
    have hnb : p ∉ b := fun hb => hn (Finset.mem_inter.mpr ⟨hp, hb⟩)
    simp only [b, Finset.mem_insert, Finset.mem_singleton] at hnb
    unfold weight
    split_ifs <;> tauto
  rw [← h]
  calc
    ∏ p ∈ s ∩ b, weight p ≤ ∏ p ∈ b, weight p :=
      Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
        (fun i _ => le_trans (by norm_num) (weight_one_le i)) (fun i _ _ => weight_one_le i)
    _ ≤ 64 := by norm_num [b, weight]

theorem card_divisors_cube_le (n : ℕ) : n.divisors.card^3 ≤ 64*n := by
  by_cases h : n = 0
  · simp [h]
  have ht : (n.divisors.card:ℚ) = ∏ p ∈ n.primeFactors, ((n.factorization p:ℚ)+1) := by
    exact_mod_cast Nat.card_divisors h
  have hn : (∏ p ∈ n.primeFactors, (p:ℚ)^(n.factorization p)) = (n:ℚ) := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self h
  suffices goal : (n.divisors.card:ℚ)^3 ≤ 64*(n:ℚ) by exact_mod_cast goal
  calc
    (n.divisors.card:ℚ)^3 = ∏ p ∈ n.primeFactors, ((n.factorization p:ℚ)+1)^3 := by
      rw [ht, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, weight p*(p:ℚ)^(n.factorization p) :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp =>
        prime_factor_bound p (n.factorization p) (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ n.primeFactors, weight p)*(n:ℚ) := by rw [Finset.prod_mul_distrib, hn]
    _ ≤ 64*(n:ℚ) := by gcongr; exact product_weights _

theorem solution_bound {c t : ℕ} (ht : 0 < t) (h : t = (c*t).divisors.card) :
    t^2 ≤ 64*c.divisors.card^3 :=
  sq_le_of_cubic ht (h.le.trans (card_divisors_mul_le c t)) (card_divisors_cube_le t)

#print axioms card_divisors_cube_le
#print axioms solution_bound
end TauSearch
