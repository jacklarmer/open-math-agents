import LeafCertificate
import ForestProduct

namespace E1052Leaf
open Finset

theorem small_parameters : ∀ q ∈ small, 2 ≤ q ∧ 2 ≤ step q ∧ step q < 23 ∧
    ∃ a : Fin 13, ∃ b : Fin 8, q+1 = 2^a.val*3^b.val := by decide +kernel

theorem factor_ge_one {q : ℕ} (hq : 0 < q) : 1 ≤ factor q := by
  have h : (0:ℚ) < q := by exact_mod_cast hq
  unfold factor
  rw [le_div_iff₀ h]
  linarith

theorem smallCap_ge_one {q : ℕ} (hq : q ∈ small) : 1 ≤ smallCap q := by
  obtain ⟨hq2, hs, _, _⟩ := small_parameters q hq
  have hm : 2*2 ≤ step q * q := Nat.mul_le_mul hs hq2
  exact one_le_mul_of_one_le_of_one_le (factor_ge_one (by omega)) (cap_ge_one (by omega))

theorem classify_leaf {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3)
    (hF : q ∉ fixed) (h17 : q ≠ 17) (hsmall : q < 4096) {a b : ℕ}
    (he : q+1 = 2^a*3^b) : q ∈ small := by
  have ha : 2^a ≤ 4096 := by
    have := Nat.le_mul_of_pos_right (2^a) (by positivity : 0 < 3^b)
    omega
  have hb : 3^b ≤ 4096 := by
    have := Nat.le_mul_of_pos_left (3^b) (by positivity : 0 < 2^a)
    omega
  have ha' : a < 13 := by
    by_contra! h
    have : 2^13 ≤ 2^a := Nat.pow_le_pow_right (by decide) h
    omega
  have hb' : b < 8 := by
    by_contra! h
    have : 3^8 ≤ 3^b := Nat.pow_le_pow_right (by decide) h
    omega
  have ht := check_leaves ⟨a,ha'⟩ ⟨b,hb'⟩
  dsimp only at ht
  rw [← he, Nat.add_sub_cancel] at ht
  exact ht hsmall hq h2 h3 hF h17

theorem small_shift_primes {q p : ℕ} (hq : q ∈ small) (hp : p.Prime) (hd : p ∣ q+1) :
    p = 2 ∨ p = 3 := by
  obtain ⟨_,_,_,a,b,he⟩ := small_parameters q hq
  rw [he] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))

theorem parent_lower {p q : ℕ} (hq : q ∈ small) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : q ∣ p+1) : step q * q - 1 ≤ p := by
  obtain ⟨hq2,_,hs,_⟩ := small_parameters q hq
  obtain ⟨t,ht⟩ := hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  have hqodd : q % 2 = 1 := (show ∀ r ∈ small, r % 2 = 1 by decide +kernel) q hq
  have ht2 : t % 2 = 0 := by
    have h := congrArg (· % 2) ht
    simp only [Nat.mul_mod, hqodd, one_mul, Nat.mod_mod] at h
    omega
  have ht0 : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    simp_all
  have hst : step q ≤ t := by
    by_contra! h
    have he : t*q-1 = p := by rw [Nat.mul_comm, ← ht]; omega
    exact (check_steps q hq ⟨t,by omega⟩ ht0 ht2 h) (he.symm ▸ hp)
  have hle := Nat.mul_le_mul_left q hst
  simp only [Nat.mul_comm q] at ht hle
  omega

theorem mersenne_leaves_bound (U : Finset ℕ) (hU : ∀ q ∈ U, 4096 ≤ q ∧ ∃ b, q+1 = 2^b) :
    (∏ q ∈ U, cap q) ≤ (2048/2047:ℚ) := by
  let e : ℕ → ℕ := fun q => Nat.log 2 (q+1)
  have he (q : ℕ) (hq : q ∈ U) : q = 2^(e q)-1 := by
    obtain ⟨_,b,h⟩ := hU q hq
    dsimp [e]
    rw [h, Nat.log_pow (by decide), ← h]
    omega
  have hinj : Set.InjOn e (↑U : Set ℕ) := by
    intro x hx y hy h
    rw [he x hx, he y hy, h]
  have hl : ∀ j ∈ U.image e, 13 ≤ j := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    by_contra! h
    have hp : 2^(e q) ≤ 2^12 := Nat.pow_le_pow_right (by decide) (by omega)
    have := he q hq
    have := (hU q hq).1
    omega
  calc
    _ = ∏ q ∈ U, cap (2^(e q)-1) := prod_congr rfl (fun q hq => congrArg cap (he q hq))
    _ = ∏ j ∈ U.image e, cap (2^j-1) := (prod_image (f := fun j => cap (2^j-1)) hinj).symm
    _ ≤ _ := mersenne_tail _ hl

def chosenCap (q : ℕ) : ℚ := if q ∈ small then smallCap q else cap q

theorem forest_bound (S D : Finset ℕ) (f : ℕ → ℕ) (hD : D ⊆ S)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (he : ∀ p ∈ D, f p ∈ S ∧ f p ∣ p+1)
    (hinj : Set.InjOn f (↑D : Set ℕ)) :
    (∏ q ∈ S, factor q) ≤ ∏ q ∈ S \ D, chosenCap q := by
  have hlarge (q : ℕ) (hq : q ∈ S) : 2 ≤ q := (hS q hq).1.two_le
  have hw (q : ℕ) (hq : q ∈ S) : 1 ≤ factor q := factor_ge_one (hS q hq).1.pos
  have hcap (q : ℕ) (hq : q ∈ S) : 1 ≤ chosenCap q := by
    unfold chosenCap
    split
    · exact smallCap_ge_one (by assumption)
    · exact cap_ge_one (hlarge q hq)
  have hnot (p : ℕ) (hp : p ∈ D) : p ∉ small := by
    intro hs
    rcases small_shift_primes hs (hS _ (he p hp).1).1 (he p hp).2 with h | h
    · exact (hS _ (he p hp).1).2.1 h
    · exact (hS _ (he p hp).1).2.2 h
  apply Unitary19Forest.product_le_leaf_caps S D f factor chosenCap hD
    (fun p hp => (he p hp).1) hinj
    (fun q hq => zero_le_one.trans (hw q hq)) (fun q hq => zero_le_one.trans (hcap q hq))
    (fun p hp => lt_of_lt_of_le zero_lt_one (hcap p (hD hp)))
  · intro p hp
    rw [chosenCap, if_neg (hnot p hp)]
    have hq := hS _ (he p hp).1
    have hparent := hS p (hD hp)
    by_cases h : f p ∈ small
    · simp only [chosenCap, if_pos h, smallCap]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hw _ (he p hp).1))
      apply cap_antitone _ (parent_lower h hparent.1 hparent.2.1 (he p hp).2)
      obtain ⟨h1,h2,_,_⟩ := small_parameters _ h
      have := Nat.mul_le_mul h2 h1
      omega
    · rw [chosenCap, if_neg h]
      obtain ⟨t,ht⟩ := (he p hp).2
      have hq2 := hq.1.two_le
      have ht2 : 2 ≤ t := by
        by_contra! hn
        interval_cases t
        · simp at ht
        · simp at ht
          obtain ⟨k,hk⟩ := hparent.1.odd_of_ne_two hparent.2.1
          obtain ⟨l,hl⟩ := hq.1.odd_of_ne_two hq.2.1
          omega
      apply chain_step hq2
      have := Nat.mul_le_mul_left (f p) ht2
      simpa only [Nat.mul_comm 2, ← ht] using this
  · intro q hq
    have hqS := (mem_sdiff.mp hq).1
    have hq2 := hlarge q hqS
    by_cases h : q ∈ small
    · simp only [chosenCap, if_pos h, smallCap]
      apply le_mul_of_one_le_right (zero_le_one.trans (hw q hqS)) (cap_ge_one ?_)
      obtain ⟨h1,h2,_,_⟩ := small_parameters q h
      have := Nat.mul_le_mul h2 h1
      omega
    · rw [chosenCap, if_neg h]
      have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq2
      unfold cap factor
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith

theorem leaf_product_bound (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ fixed ∧ q ≠ 17 ∧
      ∃ a b : ℕ, q+1=2^a*3^b)
    (hcost : (L.filter (fun q => 3 ∣ q+1)).card ≤ 19) :
    (∏ q ∈ L, chosenCap q) ≤ (∏ q ∈ small, smallCap q) * (2048/2047:ℚ)^20 := by
  let M := L.filter (fun q => q ∉ small ∧ ¬ 3 ∣ q+1)
  let K := L.filter (fun q => q ∉ small ∧ 3 ∣ q+1)
  let T := L.filter (· ∈ small)
  have notSmall (q : ℕ) (hq : q ∈ L) (hs : q ∉ small) : 4096 ≤ q := by
    obtain ⟨h1,h2,h3,h4,h5,a,b,he⟩ := hL q hq
    by_contra! h
    exact hs (classify_leaf h1 h2 h3 h4 h5 h he)
  have hm : ∀ q ∈ M, 4096 ≤ q ∧ ∃ b, q+1=2^b := by
    intro q hq
    obtain ⟨h0,hs,hn⟩ := mem_filter.mp hq
    obtain ⟨_,_,_,_,_,a,b,he⟩ := hL q h0
    refine ⟨notSmall q h0 hs,a,?_⟩
    cases b with
    | zero => simpa using he
    | succ b =>
      exact False.elim (hn (by rw [he, pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
  have hM : (∏ q ∈ M, chosenCap q) ≤ (2048/2047:ℚ) := by
    convert mersenne_leaves_bound M hm using 1
    exact prod_congr rfl (fun q hq => if_neg (mem_filter.mp hq).2.1)
  have hK : (∏ q ∈ K, chosenCap q) ≤ (2048/2047:ℚ)^19 := by
    have hck : K.card ≤ 19 := le_trans (card_le_card (show K ⊆ L.filter (fun q => 3∣q+1) from
      fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2⟩)) hcost
    calc
      _ ≤ ∏ _q ∈ K, (2048/2047:ℚ) := by
        apply prod_le_prod
        · intro q hq
          rw [chosenCap, if_neg (mem_filter.mp hq).2.1]
          exact zero_le_one.trans (cap_ge_one (hL _ (mem_filter.mp hq).1).1.two_le)
        · intro q hq
          obtain ⟨h0,hs,_⟩ := mem_filter.mp hq
          rw [chosenCap, if_neg hs]
          have hh := notSmall q h0 hs
          exact (cap_antitone (by decide : 2 ≤ 4095) (by omega)).trans (by decide +kernel)
      _ ≤ _ := by simpa only [prod_const] using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2048/2047) hck
  have hT : (∏ q ∈ T, chosenCap q) ≤ ∏ q ∈ small, smallCap q := by
    calc
      _ = ∏ q ∈ T, smallCap q := prod_congr rfl (fun q hq => if_pos (mem_filter.mp hq).2)
      _ ≤ _ := prod_le_prod_of_subset_of_one_le (fun q hq => (mem_filter.mp hq).2)
        (fun q hq => zero_le_one.trans (smallCap_ge_one (mem_filter.mp hq).2)) (fun _ hq _ => smallCap_ge_one hq)
  have hdis : Disjoint T K := disjoint_left.mpr (fun q hq hk => (mem_filter.mp hk).2.1 (mem_filter.mp hq).2)
  have hdis' : Disjoint (T ∪ K) M := by
    apply disjoint_left.mpr
    rintro q hq hm
    rcases mem_union.mp hq with ht | hk
    · exact (mem_filter.mp hm).2.1 (mem_filter.mp ht).2
    · exact (mem_filter.mp hm).2.2 (mem_filter.mp hk).2.2
  have hpart : T ∪ K ∪ M = L := by ext q; simp [T,K,M]; tauto
  have nn (q : ℕ) (hq : q ∈ L) : 0 ≤ chosenCap q := by
    unfold chosenCap
    split
    · exact zero_le_one.trans (smallCap_ge_one (by assumption))
    · exact zero_le_one.trans (cap_ge_one (hL q hq).1.two_le)
  rw [← hpart, prod_union hdis', prod_union hdis]
  have hk0 := prod_nonneg (fun q (hq : q ∈ K) => nn q (mem_filter.mp hq).1)
  have hm0 := prod_nonneg (fun q (hq : q ∈ M) => nn q (mem_filter.mp hq).1)
  have ht0 := prod_nonneg (fun q (hq : q ∈ small) => zero_le_one.trans (smallCap_ge_one hq))
  calc
    _ ≤ ((∏ q ∈ small, smallCap q)*(2048/2047:ℚ)^19)*(2048/2047) :=
      mul_le_mul (mul_le_mul hT hK hk0 ht0) hM hm0 (mul_nonneg ht0 (by positivity))
    _ = _ := by ring

end E1052Leaf
