import OMAStatements.S_oeis_a347259

namespace OMA.S_oeis_a347259

/-- A prime at most `Y` times a prime greater than `Y` uniquely determines the ordered pair. -/
theorem separated_prime_product_injective {Y r q s t : ℕ}
    (hr : r.Prime) (_hq : q.Prime) (hs : s.Prime) (ht : t.Prime)
    (hrY : r ≤ Y) (_hsY : s ≤ Y) (_hYq : Y < q) (hYt : Y < t)
    (heq : r * q = s * t) : r = s ∧ q = t := by
  have hd : r ∣ s * t := heq ▸ dvd_mul_right r q
  have hrs : r = s := by
    rcases hr.dvd_mul.mp hd with hrs | hrt
    · exact (Nat.prime_dvd_prime_iff_eq hr hs).mp hrs
    · have := (Nat.prime_dvd_prime_iff_eq hr ht).mp hrt
      omega
  subst s
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hr.pos heq⟩

/-- The frequencies `r*q` in the union of the prime-supported exponential sums are distinct. -/
theorem separated_prime_frequencies (Y : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      {x | x.1.Prime ∧ x.2.Prime ∧ x.1 ≤ Y ∧ Y < x.2} := by
  intro x hx y hy heq
  obtain ⟨h1, h2⟩ := separated_prime_product_injective hx.1 hx.2.1 hy.1 hy.2.1
    hx.2.2.1 hy.2.2.1 hx.2.2.2 hy.2.2.2 heq
  exact Prod.ext h1 h2

/-- The prime summands whose residual has small factor `r` and a prime cofactor above `Y`. -/
noncomputable def separatedFactorSummands (Y r P : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range P).filter (fun p ↦ p.Prime ∧ ∃ q, q.Prime ∧ Y < q ∧ 2 * p + r * q = P)

/-- Counting distinct small factors of separated semiprimes incurs no multiplicity loss. -/
theorem separated_factor_sum_le_ways (P Y : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≤ Y) :
    ∑ r ∈ R, (separatedFactorSummands Y r P).card ≤ ways P := by
  classical
  let F := fun r => separatedFactorSummands Y r P
  have disjoint : (R : Set ℕ).PairwiseDisjoint F := by
    intro r hr s hs hne
    apply Finset.disjoint_left.mpr
    intro p hpr hps
    obtain ⟨_, _, q, hq, hYq, heq⟩ := Finset.mem_filter.mp hpr
    obtain ⟨_, _, t, ht, hYt, het⟩ := Finset.mem_filter.mp hps
    exact hne (separated_prime_product_injective (hR r hr).1 hq (hR s hs).1 ht
      (hR r hr).2 (hR s hs).2 hYq hYt (by omega)).1
  change ∑ r ∈ R, (F r).card ≤ _
  rw [← Finset.card_biUnion disjoint]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hpP, hprime, q, hq, _, heq⟩ := Finset.mem_filter.mp hpr
  have hr' := (hR r hr).1
  have hprod : 0 < r * q := Nat.mul_pos hr'.pos hq.pos
  have hsub : P - 2 * p = r * q := by omega
  apply Finset.mem_filter.mpr
  refine ⟨hpP, hprime, by omega, ?_⟩
  rw [hsub, ArithmeticFunction.cardFactors_mul hr'.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hr', ArithmeticFunction.cardFactors_apply_prime hq]

end OMA.S_oeis_a347259
