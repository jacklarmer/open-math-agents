import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Positivity

namespace UnitaryExponent

/-- A prime shared by the exponent and the value of a positive-sign power
appears at least twice in the value, provided the prime is odd. -/
theorem common_prime_square {p b a : ℕ} (hp : p.Prime) (ho : Odd p)
    (ha : p ∣ a) (hv : p ∣ b^a + 1) : p^2 ∣ b^a + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ha
  rw [Nat.mul_comm p k, pow_mul] at hv ⊢
  let x := b^k
  change p ∣ x^p + 1 at hv
  change p^2 ∣ x^p + 1
  have hzero := (ZMod.natCast_eq_zero_iff (x^p + 1) p).mpr hv
  push_cast at hzero
  have hfermat : (x : ZMod p)^p = x := by
    simpa only [ZMod.card] using FiniteField.pow_card (x : ZMod p)
  rw [hfermat] at hzero
  have hx : p ∣ x + 1 := (ZMod.natCast_eq_zero_iff (x+1) p).mp (by push_cast; exact hzero)
  have hnx : ¬ p ∣ x := by
    intro h
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_right h).mpr hx
    exact hp.not_dvd_one h1
  have hval := padicValNat.pow_add_pow (x := x) (y := 1) ho hx hnx ho
  simp only [one_pow] at hval
  apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by positivity : x^p + 1 ≠ 0)).mpr
  have hpos := one_le_padicValNat_of_dvd (by positivity : x + 1 ≠ 0) hx
  have hpp := one_le_padicValNat_of_dvd hp.ne_zero (dvd_refl p)
  omega

/-- If the factor supplied by the 2-part has no repeated odd prime except
possibly 3, no other prime can divide both it and its exponent. -/
theorem gcd_prime_eq_three {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q^2 ∣ 2^a+1)
    (hd : p ∣ Nat.gcd a (2^a+1)) : p = 3 := by
  have h := Nat.dvd_gcd_iff.mp hd
  by_contra hp3
  by_cases h2 : p = 2
  · subst p
    have he : 2 ∣ 2^a := dvd_pow_self 2 ha
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right he).mpr h.2)
  · exact hs p hp h2 hp3 (common_prime_square hp (hp.odd_of_ne_two h2) h.1 h.2)

/-- Lift a common prime through the standard unitary-perfect balance. -/
theorem square_dvd_number {n a b p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hbalance : b^a + 1 ∣ 2*n) (hcommon : p ∣ Nat.gcd a (b^a+1)) : p^2 ∣ n := by
  obtain ⟨ha, hv⟩ := Nat.dvd_gcd_iff.mp hcommon
  have hco : (p^2).Coprime 2 := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
  exact hco.dvd_of_dvd_mul_left ((common_prime_square hp (hp.odd_of_ne_two hp2) ha hv).trans hbalance)

/-- Application to any prime-power component in the unitary-divisor product.
For a unitary perfect number the product identity is the established
`prod_eq_two_mul` lemma of the Erdős 1052 reduction. -/
theorem square_dvd_of_unitary_product {n p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q ∈ n.primeFactors)
    (hbalance : ∏ z ∈ n.primeFactors, (1 + z ^ n.factorization z) = 2*n)
    (hcommon : p ∣ Nat.gcd (n.factorization q) (q^(n.factorization q)+1)) : p^2 ∣ n := by
  apply square_dvd_number hp hp2 _ hcommon
  rw [← hbalance, Nat.add_comm]
  exact Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) hq

/-- The class of odd multiples of 509·1019 forces a repeated factor 1019. -/
theorem obstruction_518671 {n k : ℕ} (hk : Odd k)
    (hb : 2^(518671*k) + 1 ∣ 2*n) : 1019^2 ∣ n := by
  apply square_dvd_number (p := 1019) (by decide +kernel) (by decide) hb
  apply Nat.dvd_gcd
  · exact dvd_mul_of_dvd_left (by decide : 1019 ∣ 518671) _
  · have hodd : Odd (1019*k) := (show Odd 1019 by decide).mul hk
    have h := Odd.nat_add_dvd_pow_add_pow (2^509) 1 hodd
    rw [one_pow, ← pow_mul, ← Nat.mul_assoc] at h
    exact (show 1019 ∣ 2^509+1 by decide +kernel).trans h

end UnitaryExponent
