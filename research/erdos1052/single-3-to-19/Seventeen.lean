import LeafBound
import SupportForest
import ThreeBudget
import UnitarySieve

/-! # The prime 17 is forced by the finite exponent-19 balance -/

namespace E1052Support
open Finset
open E1052Leaf (factor small smallCap)

private theorem rational_balance {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p)) :
    (1+1/(2:ℚ)^m)*(1+1/3^19)*(∏ p ∈ P, factor p) = 2 := by
  have he : ((2:ℚ)^m+1)*(1+3^19)*(∏ p ∈ P, ((p:ℚ)+1)) =
      2^(m+1)*3^19*(∏ p ∈ P, (p:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_prod,Nat.cast_one,Nat.cast_ofNat]
      using congrArg (fun x : ℕ => (x : ℚ)) E
  rw [pow_succ (2:ℚ) m] at he
  have hprod : (∏ p ∈ P, (p:ℚ)) ≠ 0 := prod_ne_zero_iff.mpr
    (fun p hp => by exact_mod_cast (hP p hp).1.ne_zero)
  simp only [factor,prod_div_distrib]
  field_simp
  nlinarith only [he]

private theorem impossible_abundancy {m : ℕ} {P : Finset ℕ} (hm : 12 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p))
    (hres : (∏ q ∈ P \ fixed, factor q) ≤ (∏ q ∈ small, smallCap q)*(2048/2047:ℚ)^20) :
    False := by
  have hbal := rational_balance hP E
  have htwo : (4096:ℚ) ≤ 2^m := by
    simpa only [show (2:ℚ)^12=4096 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hm
  have hratio : (1:ℚ)+1/2^m ≤ 4097/4096 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<4096) htwo
    linarith
  have splitP : (∏ p ∈ P, factor p) = (∏ p ∈ fixed, factor p) * ∏ q ∈ P \ fixed, factor q := by
    rw [mul_comm, prod_sdiff (forced_subset hP E)]
  have facpos (q : ℕ) : 0 ≤ factor q := by unfold factor; positivity
  have hsmall := mul_le_mul hratio hres (prod_nonneg (fun q _ => facpos q))
    (by norm_num : (0:ℚ) ≤ 4097/4096)
  have hconst : (0:ℚ) ≤ (1+1/3^19)*(∏ q ∈ fixed, factor q) :=
    mul_nonneg (by positivity) (prod_nonneg (fun q _ => facpos q))
  have hstrict : (2:ℚ) < 2 := calc
    _ = (1+1/2^m)*(1+1/3^19)*((∏ p ∈ fixed, factor p)*(∏ q ∈ P \ fixed, factor q)) := by
      rw [←splitP,hbal]
    _ = ((1+1/3^19)*(∏ p ∈ fixed, factor p)) *
        ((1+1/2^m)*(∏ q ∈ P \ fixed, factor q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hconst
    _ < 2 := by
      change ((1+1/3^19)*(∏ p ∈ E1052Leaf.fixed, factor p)) *
        ((4097/4096)*((∏ q ∈ small, smallCap q)*(2048/2047)^20)) < 2
      convert E1052Leaf.numerical_gap using 1
      ring
  exact (lt_irrefl _ hstrict)

/-- The balance of a unitary perfect number with (3^{19}) as its only
repeated odd prime power forces 17 into the set of simple odd primes. -/
theorem seventeen_mem_of_balance {m : ℕ} {P : Finset ℕ} (hm : 12 ≤ m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p)) :
    17 ∈ P := by
  classical
  by_contra h17
  let S := P \ fixed
  obtain ⟨D,hD,f,he,hi,hleaves⟩ := support_forest hP E
  have hs (q : ℕ) (hq : q ∈ S) := hP q (mem_sdiff.mp hq).1
  have hf := E1052Leaf.forest_bound S D f hD hs he hi
  have hcost : ((S \ D).filter (fun q => 3 ∣ q+1)).card ≤ 19 := by
    apply (card_le_card ?_).trans (three_budget hP E)
    intro q hq
    obtain ⟨hl,hd⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hl).1).1,hd⟩
  have hl := E1052Leaf.leaf_product_bound (S \ D) (by
    intro q hq
    have hqs := (mem_sdiff.mp hq).1
    obtain ⟨hqp,hqf⟩ := mem_sdiff.mp (show q ∈ P \ fixed from hqs)
    obtain ⟨hprim,h2,h3⟩ := hP q hqp
    exact ⟨hprim,h2,h3,hqf,fun heq => h17 (heq ▸ hqp),hleaves q hq⟩) hcost
  exact impossible_abundancy hm hP E (hf.trans hl)

/-- The forced component already contributes at least thirteen factors of 2 to
the left side of the balance. -/
theorem twelve_le_of_balance {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p)) : 12 ≤ m := by
  have hF : 2^13 ∣ ∏ p ∈ fixed, (p+1) := by decide
  have hdiv : 2^13 ∣ 2^(m+1)*(3^19*(∏ p ∈ P, p)) := by
    rw [← mul_assoc, ← E]
    exact (hF.trans (prod_dvd_prod_of_subset _ _ (fun p => p+1) (forced_subset hP E))).mul_left _
  have hc : Nat.Coprime 2 (3^19*(∏ p ∈ P, p)) := by
    apply Nat.Coprime.mul_right ((by decide : Nat.Coprime 2 3).pow_right _)
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes Nat.prime_two (hP p hp).1).mpr (Ne.symm (hP p hp).2.1)
  have hd := (hc.pow_left 13).dvd_of_dvd_mul_right hdiv
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) hd)
  omega

/-- An unconditional necessary divisor in the unitary-perfect exponent-19 branch. -/
theorem seventeen_dvd_of_unitary19 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hodd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=19) :
    17 ∣ n := by
  obtain ⟨P,hP,hPn,E⟩ := E1052Residual.unitary_balance19 h hodd he
  exact hPn 17 (seventeen_mem_of_balance (twelve_le_of_balance hP E) hP E)

end E1052Support
