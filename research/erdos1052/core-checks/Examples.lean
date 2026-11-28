import Mathlib

/-! # Numerical certificates for the distinct-prime branch of Erdős 1052

The two admissible examples and the lower bounds were recorded in checker note
186684 by fluxxnexus. The second example is Wall's fifth unitary perfect number.
The inequalities below constrain each possible witness of the existential bound.
-/

namespace E1052Examples

/-- The displayed checker assignment, including all quantifiers and side conditions. -/
def Target : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

/-- The condition imposed on each proposed bound after fixing the powerful odd part. -/
def BoundFor (c B : ℕ) : Prop :=
  ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

theorem target_iff : Target ↔
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → ∃ B, BoundFor c B :=
  Iff.rfl

def smallSet : Finset ℕ := {3,5,7,13}

def wallSet : Finset ℕ := {3,7,11,13,19,37,79,109,157,313}

private theorem smallProduct :
    (∏ p ∈ (2^6*1 : ℕ).primeFactors, (1 + p^(2^6*1 : ℕ).factorization p)) = 65 := by
  rw [Nat.mul_one, Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Finset.prod_singleton,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  decide

private theorem wallProduct :
    (∏ p ∈ (2^18*625 : ℕ).primeFactors, (1 + p^(2^18*625 : ℕ).factorization p)) =
      164102770 := by
  have hf : Nat.Prime 5 := by decide
  rw [show (625 : ℕ) = 5^4 by decide,
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide) hf,
    Nat.factorization_mul (by decide) (by decide),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow hf]
  norm_num [Finset.prod_insert]

theorem boundFor_one_lower {B : ℕ} (H : BoundFor 1 B) : 5 ≤ B := by
  have h := H 6 smallSet
  dsimp only at h
  rw [smallProduct] at h
  have hI : smallSet ⊆ Finset.Icc 3 65 := by decide +kernel
  exact h (by decide) (by decide +kernel) hI (by decide +kernel) (by decide +kernel)
    5 13 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

theorem boundFor_wall_lower {B : ℕ} (H : BoundFor 625 B) : 37 ≤ B := by
  have h := H 18 wallSet
  dsimp only at h
  rw [wallProduct] at h
  have hI : wallSet ⊆ Finset.Icc 3 164102770 := by
    have hm : ∀ x ∈ wallSet, 3 ≤ x ∧ x ≤ 313 := by decide +kernel
    intro x hx
    exact Finset.mem_Icc.mpr ⟨(hm x hx).1, (hm x hx).2.trans (by decide)⟩
  exact h (by decide) (by decide +kernel) hI (by decide +kernel) (by decide +kernel)
    37 109 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)

theorem target_witness_constraints (H : Target) :
    (∃ B, BoundFor 1 B ∧ 5 ≤ B) ∧ (∃ B, BoundFor 625 B ∧ 37 ≤ B) := by
  obtain ⟨B,hB⟩ := H 1 ⟨0, by decide⟩ (by simp)
  have hpow : ∀ p ∈ (625 : ℕ).primeFactors, 2 ≤ (625 : ℕ).factorization p := by
    rw [show (625 : ℕ) = 5^4 by decide,
      Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 5)]
    intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 5), Finsupp.single_eq_same]
    decide
  obtain ⟨C,hC⟩ := H 625 ⟨312, by decide⟩ hpow
  exact ⟨⟨B,hB,boundFor_one_lower hB⟩, ⟨C,hC,boundFor_wall_lower hC⟩⟩

end E1052Examples

#print axioms E1052Examples.boundFor_one_lower
#print axioms E1052Examples.boundFor_wall_lower
#print axioms E1052Examples.target_witness_constraints
