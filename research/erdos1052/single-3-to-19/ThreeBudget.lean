import Mathlib

namespace E1052Support

theorem three_budget {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p)) :
    (P.filter (fun p => 3 ∣ p+1)).card ≤ 19 := by
  let S := P.filter (fun p => 3 ∣ p+1)
  have hprod : 3^S.card ∣ ∏ p ∈ P, (p+1) := by
    calc
      3^S.card = ∏ _ ∈ S, 3 := by simp
      _ ∣ ∏ p ∈ S, (p+1) := Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ∣ ∏ p ∈ P, (p+1) := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have prim : Nat.Prime 3 := by decide
  have hcop : Nat.Coprime 3 (2^(m+1)*(∏ p ∈ P, p)) := by
    apply Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 2).pow_right _)
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes prim (hP p hp).1).mpr (Ne.symm (hP p hp).2.2)
  have hd : 3^S.card ∣ (2^(m+1)*(∏ p ∈ P, p)) * 3^19 := by
    rw [mul_right_comm, ← E]
    exact dvd_mul_of_dvd_right hprod _
  have h := (hcop.pow_left S.card).dvd_of_dvd_mul_left hd
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (Nat.le_of_dvd (by positivity) h)

end E1052Support

#print axioms E1052Support.three_budget
