import VaryingFactor

namespace A347259FactorAudit

/-- Write the frequency claim directly on a set of pairs, independently of all auxiliary sets. -/
theorem frequencies (Y : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      {x | x.1.Prime ∧ x.2.Prime ∧ x.1 ≤ Y ∧ Y < x.2} :=
  OMA.S_oeis_a347259.separated_prime_frequencies Y

noncomputable section
open Classical in
theorem count (P Y : ℕ) (R : Finset ℕ) (hR : ∀ r ∈ R, r.Prime ∧ r ≤ Y) :
    ∑ r ∈ R, ((Finset.range P).filter (fun p => p.Prime ∧
      ∃ q : ℕ, q.Prime ∧ Y < q ∧ 2 * p + r * q = P)).card ≤
    OMA.S_oeis_a347259.ways P :=
  OMA.S_oeis_a347259.separated_factor_sum_le_ways P Y R hR
end

#print axioms frequencies
#print axioms count

end A347259FactorAudit
