import Examples
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1

/-! # The upper bound for the squarefree odd part

The classification used here is Graham's theorem, formalized by @adammcarter
and included in the sibling reduction by @Dugongue.
-/

namespace E1052Examples

/-- Graham's classification forces the exponent to equal six in the slice `c = 1`. -/
theorem boundFor_one_five : BoundFor 1 5 := by
  intro a S
  dsimp only
  intro ha _ _ hS hE p r hp hr hpr _ _ hne
  have ha0 : a ≠ 0 := by omega
  have hpf : (2 ^ a * 1).primeFactors = {2} := by
    rw [mul_one, Nat.primeFactors_prime_pow ha0 Nat.prime_two]
  have hfa : (2 ^ a * 1).factorization 2 = a := by
    rw [mul_one, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  rw [hpf, Finset.prod_singleton, hfa] at hE
  have h2b : 2 ∣ 2 ^ a * 1 := dvd_mul_of_dvd_left (dvd_pow_self 2 ha0) 1
  have hP : ∀ q ∈ S, q.Prime ∧ q ≠ 2 := fun q hq =>
    ⟨(hS q hq).1, fun h2 => (hS q hq).2 (h2 ▸ h2b)⟩
  have E : (2 ^ a + 1) * ∏ q ∈ S, (q + 1) = 2 ^ (a + 1) * ∏ q ∈ S, q := by
    have h1 : ∏ q ∈ S, (q + 1) = ∏ q ∈ S, (1 + q) :=
      Finset.prod_congr rfl fun q _ => add_comm q 1
    rw [h1, add_comm (2 ^ a) 1, hE, pow_succ]
    ring
  have h6 : a = 6 := by
    rcases OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052.core hP E (by omega) with h|h|h
    all_goals omega
  subst a
  change p * r ∣ 65 at hpr
  have factors (q : ℕ) (hq : q.Prime) (hd : q ∣ 65) : q = 5 ∨ q = 13 := by
    change q ∣ 5 * 13 at hd
    exact (hq.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp
      (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp
  have hp' := factors p hp ((dvd_mul_right p r).trans hpr)
  have hr' := factors r hr ((dvd_mul_left r p).trans hpr)
  omega

/-- Five is the least possible bound when the powerful odd part equals one. -/
theorem least_boundFor_one : IsLeast {B : ℕ | BoundFor 1 B} 5 :=
  ⟨boundFor_one_five, fun _ hB => boundFor_one_lower hB⟩

theorem boundFor_one_iff {B : ℕ} : BoundFor 1 B ↔ 5 ≤ B := by
  refine ⟨boundFor_one_lower, fun hB a S => ?_⟩
  dsimp only
  intro ha hc hI hS he p r hp hr hd hps hrs hne
  exact (boundFor_one_five a S ha hc hI hS he p r hp hr hd hps hrs hne).trans hB

end E1052Examples
