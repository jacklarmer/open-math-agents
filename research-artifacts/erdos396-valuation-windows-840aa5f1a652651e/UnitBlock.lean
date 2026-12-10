import BlockExtrema

namespace OMA.CarryShell

/-- For an exact `p^E` cofactor, the next power fails precisely when the
remaining cofactor is prime to `p`. -/
theorem next_power_not_dvd_cofactor {p : ℕ} (hp : 0 < p) (E x : ℕ) :
    (¬ p^(E+1) ∣ p^E*x) ↔ ¬p ∣ x := by
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp _)]

private theorem block_residue_dvd_iff {p m : ℕ} (hm : 0 < m) (a r : ℕ) :
    p ∣ a*p^m+r ↔ p ∣ r :=
  Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow_self p hm.ne') a)

/-- At an odd prime the first unit of a positive-width block realizes the
unrestricted minimum valuation. -/
theorem unit_block_min_witness {p m : ℕ} (hp : p.Prime) (odd : Odd p)
    (hm : 0 < m) (a : ℕ) :
    1 < p^m ∧ ¬p ∣ a*p^m+1 ∧
      (a*p^m+1).centralBinom.factorization p = a.centralBinom.factorization p := by
  have gtp : 2 < p := by
    obtain ⟨k,hk⟩ := odd
    have := hp.two_le
    omega
  have ple : p ≤ p^m := by simpa using (Nat.pow_le_pow_right hp.pos hm : p^1 ≤ p^m)
  have gt := gtp.trans_le ple
  refine ⟨by omega, ?_, ?_⟩
  · rw [block_residue_dvd_iff hm]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  · rw [centralBinom_factorization_block hp (by omega), if_neg (by omega),
      show (1 : ℕ).centralBinom = 2 by decide,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) gtp)]
    omega

/-- The last residue is a unit and realizes the unrestricted maximum at every
prime, including two. -/
theorem unit_block_max_witness {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (a : ℕ) :
    p^m-1 < p^m ∧ ¬p ∣ a*p^m+(p^m-1) ∧
      (a*p^m+(p^m-1)).centralBinom.factorization p =
        a.centralBinom.factorization p + m + (2*a+1).factorization p := by
  have big : 1 < p^m := one_lt_pow' hp.one_lt hm.ne'
  refine ⟨by omega, ?_, ?_⟩
  · rw [block_residue_dvd_iff hm]
    intro bad
    have next : p ∣ (p^m-1)+1 := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ p^m)] using dvd_pow_self p hm.ne'
    have gone := (Nat.dvd_add_right bad).mp next
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hp.one_lt) gone
  · rw [centralBinom_factorization_block hp (by omega), block_last_carries hp, if_pos (by omega)]

/-- Divisibility throughout an odd-prime block can be tested at its prefix
even after retaining only exact cofactors. -/
theorem unit_block_all_iff {p m a : ℕ} (hp : p.Prime) (odd : Odd p) (hm : 0 < m) (e : ℕ) :
    (∀ r < p^m, ¬p ∣ a*p^m+r → p^e ∣ (a*p^m+r).centralBinom) ↔ p^e ∣ a.centralBinom := by
  constructor
  · intro all
    obtain ⟨hr, hu, hv⟩ := unit_block_min_witness hp odd hm a
    have h := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp (all 1 hr hu)
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr (hv ▸ h)
  · intro root r hr _
    exact (block_all_iff hp e).mpr root r hr

/-- A prime-to-`p` cofactor can meet the required valuation exactly when any
cofactor in the same block can. -/
theorem unit_block_some_iff {p m a : ℕ} (hp : p.Prime) (hm : 0 < m) (e : ℕ) :
    (∃ r < p^m, ¬p ∣ a*p^m+r ∧ p^e ∣ (a*p^m+r).centralBinom) ↔
      e ≤ a.centralBinom.factorization p + m + (2*a+1).factorization p := by
  constructor
  · rintro ⟨r, hr, _, hd⟩
    exact (block_some_iff hp hm e).mp ⟨r, hr, hd⟩
  · intro bound
    obtain ⟨hr,hu,hv⟩ := unit_block_max_witness hp hm a
    refine ⟨_, hr, hu, (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr ?_⟩
    rw [hv]
    exact bound

end OMA.CarryShell

#print axioms OMA.CarryShell.unit_block_all_iff
#print axioms OMA.CarryShell.unit_block_some_iff
#print axioms OMA.CarryShell.next_power_not_dvd_cofactor
