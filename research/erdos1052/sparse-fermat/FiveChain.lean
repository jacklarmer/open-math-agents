import FermatWitness
import ForcedWitness
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1

/-! # The sixteenth power forced on the sparse-kernel branch

The accepted no-five-chain bound supplies the parent of 5. The singleton
admissibility inequality excludes 17 and 257 from the repeated-prime kernel.
-/

namespace E1052Residue

theorem mem_admissible_ge {S : Finset ℕ}
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    {q : ℕ} (hq : q ∈ S) : 2100 ≤ q := by
  have h := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.admissible_of_subset
    (Finset.singleton_subset_iff.mpr hq) hs hΛ).2
  simp only [Finset.prod_singleton, Finset.card_singleton, Nat.cast_one] at h
  have hq' : (128 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hs q hq).1
  rw [div_le_iff₀ (by linarith)] at h
  have hq'' : (2100 : ℚ) ≤ q := by linarith
  exact_mod_cast hq''

theorem small_two_mod_three_not_dvd {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h9 : ¬9 ∣ n) (he5 : n.factorization 5 = 1)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (hqp : q.Prime) (hq3 : q%3=2) (hq5 : q ≠ 5) (hq2 : q ≠ 2)
    (hql : q < 2100) : ¬q ∣ n := by
  intro hqd
  obtain ⟨k,hk⟩ := even_of_five_source hn h9 he5 hqp hq5 hq3
  have hpos := hqp.factorization_pos_of_dvd hn.2.ne' hqd
  have hqS := (hS q).2 ⟨hqp,hq2,(hqp.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩
  exact hql.not_ge (mem_admissible_ge hs hΛ hqS)

/-- For a finite family sharing an allowed set of repeated odd primes, at most
that many distinct Fermat indices can occur. -/
theorem family_index_card {U S : Finset ℕ}
    (hU : ∀ n ∈ U, Erdos1052.IsUnitaryPerfect n ∧ 2 ∣ n ∧ ¬9 ∣ n ∧
      n.factorization 5 = 1 ∧ 4 ∣ n.factorization 2)
    (hS : ∀ n ∈ U, ∀ z, z.Prime → z ≠ 2 → z^2 ∣ n → z ∈ S) :
    (U.image (fun n => (n.factorization 2).factorization 2)).card ≤ S.card := by
  apply card_fermat_indices_le
  intro t ht
  obtain ⟨n,hnU,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hn,h2,h9,h5,h4⟩ := hU n hnU
  obtain ⟨z,hz,hzd,_,hzn,_⟩ := fermat_kernel_witness hn rfl h2 h9 h5
    (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h2) h4
  have hne : z ≠ 2 := fun he => (Nat.odd_fermatNumber _).not_two_dvd_nat (he ▸ hzd)
  exact ⟨z,hS n hnU z hz hne hzn,hz,hzd⟩

set_option maxRecDepth 4096 in
/-- Every unitary perfect number with an admissible repeated-prime set and
`v₂(n) ≡ 16 (mod 32)` is divisible by `65537^16`. -/
theorem sparse_fermat_four_power {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (ha : padicValNat 2 n % 32 = 16) : 65537^16 ∣ n := by
  have hn0 := hn.2.ne'
  have hpr (q : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hqs : q ∉ S) :
      n.factorization q = 1 := by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpos := hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
    have hnot : ¬2 ≤ n.factorization q := fun he =>
      hqs ((hS q).2 ⟨hqp,hq2,(hqp.pow_dvd_iff_le_factorization hn0).2 he⟩)
    omega
  have hchain : 5 ∣ n ∧ ∃ r, r.Prime ∧ r ∣ n ∧ r ∉ S ∧ 5 ∣ r+1 := by
    by_contra hno
    have hsmall := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1.two_adic_le_nine_of_no_five_chain
      hn (fun q hq => ⟨((hS q).1 hq).1,hs q hq⟩) hΛ hpr
      (fun h5 _ r hr hd hout hp => hno ⟨h5,r,hr,hd,hout,hp⟩)
    omega
  obtain ⟨h5,r,hr,hrd,hrs,hr5⟩ := hchain
  have hr2 : r ≠ 2 := by rintro rfl; norm_num at hr5
  have hre := hpr r (Nat.mem_primeFactors.mpr ⟨hr,hrd,hn0⟩) hr2 hrs
  have he5 := factorization_one_below hn0 (by decide : Nat.Prime 5) (by decide) h5 hS
    (fun q hq => (hs q hq).1) (by decide)
  have h9 : ¬9 ∣ n := fun h => by
    have := (hs 3 ((hS 3).2 ⟨Nat.prime_three,by decide,h⟩)).1
    omega
  have ha' : n.factorization 2 % 32 = 16 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 := Nat.dvd_of_factorization_pos (p := 2) (n := n) (by omega)
  exact fermat_four_power_dvd hn h2 ha' h9 he5
    (small_two_mod_three_not_dvd hn h9 he5 hS hs hΛ
      (by norm_num) (by decide) (by decide) (by decide) (by decide))
    (small_two_mod_three_not_dvd hn h9 he5 hS hs hΛ
      (by norm_num) (by decide) (by decide) (by decide) (by decide)) hr hrd hre hr5

end E1052Residue

#print axioms E1052Residue.sparse_fermat_four_power
