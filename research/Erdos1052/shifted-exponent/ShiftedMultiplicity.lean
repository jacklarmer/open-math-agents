import CheckedExponentBudget

namespace ShiftSeed

open UnitaryMultiplicity

/-- All six simple primes forced by the 3^11-component. -/
theorem fixed_primes {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p)) :
    ({67,661,17,331,83,7} : Finset ℕ) ⊆ P := by
  have source : ForcedSources (2^a+1) 11 P := by
    intro r hr hgt hsource
    apply forced_mem_not_dvd hp E hr (by omega) (by omega)
    rcases hsource with hs | ⟨s,hs,hd⟩
    · exact hs.mul_right _
    · exact (hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hs)).mul_left _
  have h67 := (source 67 (by decide +kernel) (by decide) (Or.inl (by decide +kernel))).1
  have h661 := (source 661 (by decide +kernel) (by decide) (Or.inl (by decide +kernel))).1
  have h17 := (source 17 (by decide +kernel) (by decide) (Or.inr ⟨67,h67,by decide⟩)).1
  have h331 := (source 331 (by decide +kernel) (by decide) (Or.inr ⟨661,h661,by decide⟩)).1
  have h83 := (source 83 (by decide +kernel) (by decide) (Or.inr ⟨331,h331,by decide⟩)).1
  have h7 := (source 7 (by decide +kernel) (by decide) (Or.inr ⟨83,h83,by decide⟩)).1
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- An ordinary prime cannot divide two distinct successors in the simple-prime product. -/
theorem no_shared_successor {a r s p : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))
    (hr : r ∈ P) (hs : s ∈ P) (hrs : s ≠ r)
    (hprime : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (hpr : p ∣ r+1) (hps : p ∣ s+1) : False := by
  have hs' : s ∈ P.erase r := Finset.mem_erase.mpr ⟨hrs,hs⟩
  have hsq : p^2 ∣ ∏ x ∈ P, (x+1) := by
    rw [pow_two, ← Finset.mul_prod_erase P (fun x : ℕ => x+1) hr]
    exact mul_dvd_mul hpr (hps.trans (Finset.dvd_prod_of_mem _ hs'))
  have hprod : p ∣ ∏ x ∈ P, (x+1) := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  have eq' : (∏ x ∈ P,(x+1))*((2^a+1)*(1+3^11)) = 2^(a+1)*3^11*∏ x ∈ P,x := by
    simpa only [mul_comm (∏ x ∈ P,(x+1))] using E
  exact (simple_prime_of_balance hp hprime h2 h3 eq' hprod).2 hsq

theorem shift_identity {a q : ℕ} (ha : 2 ≤ a) (hseed : 3*q = 2^a+1) :
    3*(q+1) = 4*(2^(a-2)+1) := by
  have hpow : 2^a = 4*2^(a-2) := by
    calc
      2^a = 2^(2+(a-2)) := by congr 1; omega
      _ = 4*2^(a-2) := by rw [pow_add]; norm_num
  omega

theorem five_not_dvd_odd {t : ℕ} (ht : Odd t) : ¬ 5 ∣ 2^t+1 := by
  have hx : 2^(4*(t/4)) ≡ 1 [MOD 5] := by
    rw [pow_mul]
    simpa only [one_pow] using (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (t/4)
  have hy : 2^t ≡ 2^(t%4) [MOD 5] := by
    calc
      2^t = 2^(t%4) * 2^(4*(t/4)) := by rw [← pow_add, Nat.mod_add_div]
      _ ≡ 2^(t%4) [MOD 5] := by simpa only [mul_one] using hx.mul_left (2^(t%4))
  have hz : (2^t+1)%5 = (2^(t%4)+1)%5 := hy.add_right 1
  rw [Nat.dvd_iff_mod_eq_zero, hz]
  obtain ⟨j,hj⟩ := ht
  have hm : t%4=1 ∨ t%4=3 := by omega
  rcases hm with h | h <;> rw [h] <;> decide

theorem remove_five {t q : ℕ} {P : Finset ℕ} (ht : Odd t)
    (hs : (2^t+1).primeFactors.filter (fun p => p%3=2) ⊆ P \ {17,83,q}) :
    (2^t+1).primeFactors.filter (fun p => p%3=2) ⊆ P \ {5,17,83,q} := by
  intro p hp
  obtain ⟨hP,hex⟩ := Finset.mem_sdiff.mp (hs hp)
  refine Finset.mem_sdiff.mpr ⟨hP,?_⟩
  rw [Finset.mem_insert]
  rintro (rfl | h)
  · exact five_not_dvd_odd ht (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  · exact hex h

end ShiftSeed

namespace ShiftSeed

open UnitaryMultiplicity

private theorem divisor_dvd_shift_successor {a q d : ℕ} (ha : 2 ≤ a) (hseed : 3*q = 2^a+1)
    (hc : d.Coprime 3) (hd : d ∣ 2^(a-2)+1) : d ∣ q+1 := by
  have h := hd.mul_left 4
  rw [← shift_identity ha hseed] at h
  exact hc.dvd_of_dvd_mul_left h

theorem divisor_offset_support {a b q : ℕ} {P : Finset ℕ}
    (ha : Odd a) (hba : b ∣ a) (hb : 12 ≤ b) (hseed : 3*q = 2^b+1) (hq : q.Prime) (hp : ∀ p ∈ P,p.Prime)
    (E : (2^a+1)*(1+3^11)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^11*∏ p ∈ P,p) :
    661 < q ∧ q ∈ P ∧
    (∀ p, p.Prime → p%3 = 2 → ¬ p^2 ∣ 2^(b-2)+1) ∧
    (2^(b-2)+1).primeFactors.filter (fun p => p%3=2) ⊆ P \ {17,83,q} := by
  have hpowb : 4096 ≤ 2^b := calc
    4096 = 2^12 := by decide
    _ ≤ 2^b := Nat.pow_le_pow_right (by decide) hb
  have hbig : 661 < q := by omega
  have hdiv : 2^b+1 ∣ 2^a+1 := by
    obtain ⟨k,rfl⟩ := hba
    simpa only [one_pow, pow_mul] using ((Nat.odd_mul.mp ha).2).nat_add_dvd_pow_add_pow (2^b) 1
  have hqdiv : q ∣ 2^a+1 := by
    apply dvd_trans _ hdiv
    rw [← hseed]
    exact dvd_mul_left q 3
  have hqmem := (simple_prime_of_balance hp hq (by omega) (by omega)
    (by simpa only [mul_assoc] using E) hqdiv).1
  have hdivq := Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hqmem
  have h2 : ¬ 2 ∣ 2^(b-2)+1 := fun h =>
    Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self 2 (by omega : b-2≠0))).mpr h)
  have hfoot := fixed_primes hp E
  refine ⟨hbig,hqmem,?_,?_⟩
  · intro p hprime hm hs
    have hd := (dvd_pow_self p (by decide : 2≠0)).trans hs
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hd)
    have hp3 : p ≠ 3 := by omega
    have hco := (Nat.coprime_primes hprime Nat.prime_three).mpr hp3
    have hd' := divisor_dvd_shift_successor (by omega) hseed (hco.pow_left 2) hs
    have hsq := hd'.trans hdivq
    have eq' : (∏ x ∈ P,(x+1))*((2^a+1)*(1+3^11)) = 2^(a+1)*3^11*∏ x ∈ P,x := by
      simpa only [mul_comm (∏ x ∈ P,(x+1))] using E
    exact (simple_prime_of_balance hp hprime hp2 hp3 eq'
      ((dvd_pow_self p (by decide : 2≠0)).trans hsq)).2 hsq
  · intro p hpF
    obtain ⟨hpf,hm⟩ := Finset.mem_filter.mp hpF
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hpf
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hd)
    have hp3 : p ≠ 3 := by omega
    have hd' := divisor_dvd_shift_successor (by omega) hseed
      ((Nat.coprime_primes hprime Nat.prime_three).mpr hp3) hd
    have hpP := (forced_mem_not_dvd hp E hprime hp2 hp3
      ((hd'.trans hdivq).mul_left (1+3^11))).1
    refine Finset.mem_sdiff.mpr ⟨hpP,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact no_shared_successor hp E hqmem (hfoot (by decide : 67 ∈ _)) (by omega)
        hprime hp2 hp3 hd' (by decide)
    · exact no_shared_successor hp E hqmem (hfoot (by decide : 331 ∈ _)) (by omega)
        hprime hp2 hp3 hd' (by decide)
    · exact hprime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hd')

end ShiftSeed

namespace ShiftLedger

private theorem val_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*y).factorization 3 = x.factorization 3 + y.factorization 3 := by
  rw [Nat.factorization_mul hx hy, Finsupp.add_apply]

/-- The seed's successor consumes one factor of 3 for each factor of 3 in
the shifted exponent. -/
theorem shifted_seed_valuation {a q : ℕ} (ha : 2 ≤ a) (hao : Odd a)
    (hseed : 3*q = 2^a+1) : (q+1).factorization 3 = (a-2).factorization 3 := by
  have hpow : 2^a = 2^(a-2)*4 := by
    calc
      2^a = 2^((a-2)+2) := by rw [Nat.sub_add_cancel ha]
      _ = 2^(a-2)*4 := by rw [pow_add]; rfl
  have hrel : 3*(q+1) = 4*(2^(a-2)+1) := by omega
  have hodd : Odd (a-2) := by
    obtain ⟨j,hj⟩ := hao
    exact ⟨j-1, by omega⟩
  have hv := congrArg (fun t : ℕ => t.factorization 3) hrel
  change (3*(q+1)).factorization 3 = (4*(2^(a-2)+1)).factorization 3 at hv
  rw [val_mul (by decide) (by positivity), val_mul (by decide) (by positivity),
    UnitaryMultiplicity.threeFactorizationTexp hodd] at hv
  have h3 : (3 : ℕ).factorization 3 = 1 := Nat.prime_three.factorization_self
  have h4 : (4 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  omega

/-- Removing the three fixed simple primes leaves six factors of three,
distributed over the exponent and the successors of the remaining primes. -/
theorem fixed_residual {a : ℕ} {P : Finset ℕ} (hao : Odd a)
    (h5 : 5 ∈ P) (h17 : 17 ∈ P) (h83 : 83 ∈ P) (hp : ∀ p ∈ P, p.Prime) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P,p)) :
    a.factorization 3 + ∑ p ∈ P \ {5,17,83}, (p+1).factorization 3 = 6 := by
  have hmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      (x*y).factorization 3 = x.factorization 3 + y.factorization 3 := by
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  have hpf {p : ℕ} (hm : p ∈ P) : p.factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hm)).mp hd ▸ hm)
  have hlpos : ∏ p ∈ P, (p+1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hrpos : ∏ p ∈ P, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero
  have hr0 : (∏ p ∈ P,p).factorization 3 = 0 := by
    rw [Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)]
    exact Finset.sum_eq_zero fun _ hm => hpf hm
  have h23 : (2^(a+1)).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hs := congrArg (fun t : ℕ => t.factorization 3) E
  change ((2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1))).factorization 3 =
    (2^(a+1)*3^11*(∏ p ∈ P,p)).factorization 3 at hs
  rw [hmul (by positivity) hlpos, hmul (by positivity) (by positivity),
    hmul (by positivity) hrpos, hmul (by positivity) (by positivity),
    UnitaryMultiplicity.threeFactorizationTexp hao,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 1+3^11),
    h23, Nat.factorization_pow_self Nat.prime_three, hr0,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)] at hs
  have hsub : ({5,17,83} : Finset ℕ) ⊆ P := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact h5
    · exact h17
    · exact h83
  have hsplit := Finset.sum_sdiff (f := fun p : ℕ => (p+1).factorization 3) hsub
  have hv : (∑ p ∈ ({5,17,83} : Finset ℕ), (p+1).factorization 3) = 4 := by decide +kernel
  simp only [Nat.succ_eq_add_one] at hs
  omega

/-- A prime seed from an odd divisor of the ambient exponent consumes the
3-adic valuation of its own shifted exponent, alongside that of the ambient
exponent itself. The identity depends only on membership of the seed. -/
theorem exact_divisor_residual {a b q : ℕ} {P : Finset ℕ} (hao : Odd a)
    (hb : 2 ≤ b) (hbo : Odd b) (hseed : 3*q = 2^b+1) (hbig : 661 < q) (hq : q ∈ P)
    (h5 : 5 ∈ P) (h17 : 17 ∈ P) (h83 : 83 ∈ P) (hp : ∀ p ∈ P, p.Prime) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P,p)) :
    a.factorization 3 + (b-2).factorization 3 +
      ∑ p ∈ P \ {5,17,83,q}, (p+1).factorization 3 = 6 := by
  have hbase := fixed_residual hao h5 h17 h83 hp h3 E
  have hqr : q ∈ P \ {5,17,83} := Finset.mem_sdiff.mpr ⟨hq, by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega⟩
  have hset : (P \ {5,17,83}) \ {q} = P \ {5,17,83,q} := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hsplit := Finset.sum_eq_add_sum_sdiff_singleton_of_mem
    (f := fun p : ℕ => (p+1).factorization 3) hqr
  rw [hset, shifted_seed_valuation hb hbo hseed] at hsplit
  omega

end ShiftLedger

namespace ShiftCombination

/-- The support of the factors in the class two modulo three charges at least
one unit per prime in the residual 3-adic budget. -/
theorem offset_weight_le {t B : ℕ} {R : Finset ℕ} (ht : Odd t)
    (hsq : ∀ p : ℕ, p.Prime → p % 3 = 2 → ¬ p^2 ∣ 2^t+1)
    (hsub : (2^t+1).primeFactors.filter (fun p => p%3=2) ⊆ R)
    (hbudget : t.factorization 3 + ∑ p ∈ R, (p+1).factorization 3 ≤ B) :
    t.factorization 3 + UnitaryMultiplicity.omegaTwo t ≤ B := by
  let Q := (2^t+1).primeFactors.filter (fun p => p%3=2)
  have hs : Q.card ≤ ∑ p ∈ R, (p+1).factorization 3 := by
    calc
      Q.card = ∑ _ ∈ Q, 1 := by simp
      _ ≤ ∑ p ∈ Q, (p+1).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        have hr : p % 3 = 2 := (Finset.mem_filter.mp hp).2
        apply (Nat.prime_three.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  have h := UnitaryMultiplicity.omegaTwo_le_two_pow_add_one ht
  rw [UnitaryMultiplicity.omegaTwo_eq_card_of_no_square (by positivity) hsq] at h
  change UnitaryMultiplicity.omegaTwo t ≤ Q.card at h
  omega

end ShiftCombination

namespace ShiftSeed

theorem divisor_six_of_balance {a b q : ℕ} {P : Finset ℕ} (hao : Odd a)
    (hba : b ∣ a) (hb : 12 ≤ b) (hseed : 3*q = 2^b+1)
    (hq : q.Prime) (hp : ∀ p ∈ P, p.Prime) (h3 : 3 ∉ P) (h5 : 5 ∈ P)
    (E : (2^a+1)*(1+3^11)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^11*(∏ p ∈ P,p)) :
    a.factorization 3 + (b-2).factorization 3 + UnitaryMultiplicity.omegaTwo (b-2) ≤ 6 := by
  obtain ⟨hbig,hmem,hsq,hsub⟩ := divisor_offset_support hao hba hb hseed hq hp E
  have hfixed := fixed_primes hp E
  have hbo : Odd b := by
    obtain ⟨k,hk⟩ := hba
    exact (Nat.odd_mul.mp (hk ▸ hao : Odd (b*k))).1
  have hledger := ShiftLedger.exact_divisor_residual hao (by omega) hbo hseed hbig hmem h5
    (hfixed (by decide : 17 ∈ _)) (hfixed (by decide : 83 ∈ _)) hp h3 E
  obtain ⟨k,hk⟩ := hbo
  have hsodd : Odd (b-2) := ⟨k-1,by omega⟩
  have h := ShiftCombination.offset_weight_le (B := 6-a.factorization 3) hsodd hsq
    (remove_five hsodd hsub) (by omega)
  omega

end ShiftSeed
