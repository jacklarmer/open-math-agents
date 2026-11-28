import BalanceRules

/-! # The residual support after removing the component forced by (3^{19}+1) -/

namespace E1052Support
open Finset

def fixed : Finset ℕ := {5,7,11,13,23,31,131,389,2851,101917}

theorem forced_subset {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p)) :
    fixed ⊆ P := by
  have R := E1052Residual.rules_of_balance (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) E
  have h₁ := R.fixed 2851 (by norm_num) (by decide) (by decide) (by decide)
  have h₂ := R.fixed 101917 (by norm_num) (by decide) (by decide) (by decide)
  have h₃ := R.step h₂ (by norm_num : Nat.Prime 389) (by decide) (by decide) (by decide)
  have h₄ := R.step h₂ (by norm_num : Nat.Prime 131) (by decide) (by decide) (by decide)
  have h₅ := R.step h₃ (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide)
  have h₆ := R.step h₅ (by decide : Nat.Prime 7) (by decide) (by decide) (by decide)
  have h₇ := R.step h₃ (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)
  have h₈ := R.step h₄ (by decide : Nat.Prime 11) (by decide) (by decide) (by decide)
  have h₉ := R.step h₁ (by decide : Nat.Prime 23) (by decide) (by decide) (by decide)
  have h₁₀ := R.step h₁ (by decide : Nat.Prime 31) (by decide) (by decide) (by decide)
  simp only [fixed, insert_subset_iff, singleton_subset_iff]
  exact ⟨h₇,h₆,h₈,h₅,h₉,h₁₀,h₄,h₃,h₁,h₂⟩

private theorem fixed_source : ∀ q ∈ fixed, q ∣ (1+3^19)*(∏ r ∈ fixed, (r+1)) := by
  decide

private theorem simple_not_square {m q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hqP : q ∈ P) :
    ¬ q*q ∣ 2^(m+1)*3^19*(∏ p ∈ P, p) := by
  obtain ⟨hq,h2,h3⟩ := hP q hqP
  intro hs
  rw [← Finset.mul_prod_erase P (fun p => p) hqP, mul_left_comm] at hs
  have hd := Nat.dvd_of_mul_dvd_mul_left hq.pos hs
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h))
  · obtain ⟨r,hr,hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    exact (Finset.ne_of_mem_erase hr) ((Nat.prime_dvd_prime_iff_eq hq
      (hP r (Finset.mem_of_mem_erase hr)).1).mp hqr).symm

/-- A new simple prime cannot contribute another copy of a forced prime. -/
theorem residual_closed {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p))
    {p q : ℕ} (hp : p ∈ P \ fixed) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (hd : q ∣ p+1) :
    q ∈ P \ fixed := by
  have R := E1052Residual.rules_of_balance (fun t ht => ⟨(hP t ht).1,(hP t ht).2.1⟩) E
  have hqP := R.step (mem_sdiff.mp hp).1 hq h2 h3 hd
  refine mem_sdiff.mpr ⟨hqP,?_⟩
  intro hF
  have h₁ := fixed_source q hF
  have h₂ := hd.trans (Finset.dvd_prod_of_mem (fun t => t+1) hp)
  apply simple_not_square (m:=m) hP hqP
  rw [← E]
  have he : (2^m+1)*((1+3^19)*(∏ r ∈ fixed, (r+1))*(∏ r ∈ P \ fixed, (r+1))) =
      (2^m+1)*(1+3^19)*(∏ r ∈ P, (r+1)) := by
    rw [← prod_sdiff (f:=fun r => r+1) (forced_subset hP E)]
    ring
  rw [← he]
  exact (mul_dvd_mul h₁ h₂).mul_left _

private theorem smooth23 {n : ℕ} (hn : n ≠ 0) (h : ∀ q ∈ n.primeFactors, q=2 ∨ q=3) :
    ∃ b c : ℕ, n=2^b*3^c := by
  refine ⟨n.factorization 2,n.factorization 3,?_⟩
  have hs : n.primeFactors ⊆ {2,3} := by
    intro q hq
    simpa using h q hq
  calc
    n = ∏ q ∈ n.primeFactors, q^n.factorization q := Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ q ∈ ({2,3} : Finset ℕ), q^n.factorization q := by
      apply prod_subset hs
      intro q _ hq
      have he : n.factorization q=0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hq)
      simp [he]
    _ = _ := by simp

theorem support_forest {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^m+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^19*(∏ p ∈ P, p)) :
    ∃ D ⊆ P \ fixed, ∃ f : ℕ → ℕ,
      (∀ p ∈ D, f p ∈ P \ fixed ∧ f p ∣ p+1) ∧ Set.InjOn f (↑D : Set ℕ) ∧
      (∀ q ∈ (P \ fixed) \ D, ∃ b c : ℕ, q+1=2^b*3^c) := by
  classical
  let S := P \ fixed
  let child (p : ℕ) := ∃ q ∈ S, q ∣ p+1
  let D := S.filter child
  let f (p : ℕ) := if h : child p then h.choose else 0
  have R := E1052Residual.rules_of_balance (fun t ht => ⟨(hP t ht).1,(hP t ht).2.1⟩) E
  have hd : D ⊆ S := filter_subset _ _
  have edge (p : ℕ) (hp : p ∈ D) : f p ∈ S ∧ f p ∣ p+1 := by
    have h : child p := (mem_filter.mp hp).2
    simpa only [f, dif_pos h] using h.choose_spec
  refine ⟨D,hd,f,edge,?_,?_⟩
  · intro p hp r hr heq
    have ep := edge p hp
    have er := edge r hr
    obtain ⟨hq,h2,h3⟩ := hP _ (mem_sdiff.mp ep.1).1
    exact R.unique (mem_sdiff.mp (hd hp)).1 (mem_sdiff.mp (hd hr)).1 hq h2 h3 ep.2 (heq ▸ er.2)
  · intro p hp
    obtain ⟨hpS,hpD⟩ := mem_sdiff.mp hp
    apply smooth23 (Nat.succ_ne_zero p)
    intro q hq
    by_contra! h
    have hdvd := Nat.dvd_of_mem_primeFactors hq
    have hqs := residual_closed hP E hpS (Nat.prime_of_mem_primeFactors hq) h.1 h.2 hdvd
    exact hpD (mem_filter.mpr ⟨hpS,⟨q,hqs,hdvd⟩⟩)

end E1052Support
