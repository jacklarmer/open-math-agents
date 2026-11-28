import OMAStatements.S_oeis_a202272
import Mathlib

/-!
# Classification of decimal words containing every nonempty digit subset sum

Proof for the conjecture in OEIS A202272, proposed by Jaroslav Krizek.
Source: https://oeis.org/A202272
Credit: @jacklarmer
-/

namespace OMA.S_oeis_a202272

def firstDigit (n : ℕ) : ℕ := (numeral n).headD 0

private def CompleteSums (xs : List ℕ) : Prop :=
  ∀ j ≤ xs.sum, ∃ us : List ℕ, us.Sublist xs ∧ us.sum = j

private theorem complete_nil : CompleteSums [] := by
  intro j hj
  exact ⟨[], .refl _, by simpa using (Nat.eq_zero_of_le_zero hj).symm⟩

private theorem complete_cons {xs : List ℕ} (d : ℕ)
    (hd : d ≤ xs.sum + 1) (hc : CompleteSums xs) : CompleteSums (d :: xs) := by
  intro j hj
  simp only [List.sum_cons] at hj
  by_cases small : j ≤ xs.sum
  · obtain ⟨us, hs, hu⟩ := hc j small
    exact ⟨us, hs.cons _, hu⟩
  · obtain ⟨us, hs, hu⟩ := hc (j - d) (by omega)
    exact ⟨d :: us, hs.cons_cons _, by simp only [List.sum_cons]; omega⟩

private def seedDigits : List ℕ := [9, 8, 7, 6, 5, 4, 3, 2, 1]

private theorem complete_seed : CompleteSums seedDigits := by
  unfold seedDigits
  repeat' apply complete_cons _ (by decide)
  exact complete_nil

private theorem complete_extra (xs : List ℕ) (hd : ∀ d ∈ xs, d < 10) :
    CompleteSums (xs ++ seedDigits) := by
  induction xs with
  | nil => exact complete_seed
  | cons x xs ih =>
    apply complete_cons
    · have hx := hd x (by simp)
      change x ≤ (xs ++ seedDigits).sum + 1
      rw [List.sum_append]
      have hseed : seedDigits.sum = 45 := by decide
      omega
    · exact ih fun d h => hd d (by simp [h])

/-- Containing every nonzero digit forces contiguous coverage of all positive sums. -/
theorem full_interval (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10)
    (all : ∀ d : ℕ, 1 ≤ d → d ≤ 9 → d ∈ ds) (h : Qualifies ds) :
    45 ≤ ds.sum ∧ ∀ j : ℕ, 1 ≤ j → j ≤ ds.sum → numeral j <:+: ds := by
  have embedded : seedDigits.Subperm ds := by
    apply List.subperm_of_subset (by decide : seedDigits.Nodup)
    intro d hd'
    simp [seedDigits] at hd'
    exact all d (by omega) (by omega)
  obtain ⟨ordered, hseed, hs⟩ := embedded
  obtain ⟨extras, hx⟩ := hs.exists_perm_append
  have hp : ds.Perm (extras ++ seedDigits) :=
    (hx.trans (hseed.append_right extras)).trans List.perm_append_comm
  have total := hp.sum_eq
  have hs' : seedDigits.sum = 45 := by decide
  constructor
  · rw [total, List.sum_append, hs']
    omega
  · intro j hj hj'
    have hbound : ∀ d ∈ extras, d < 10 := by
      intro d hm
      exact hd d (hp.mem_iff.mpr (List.mem_append_left _ hm))
    obtain ⟨us, hus, heq⟩ := complete_extra extras hbound j (total ▸ hj')
    have sub : us.Subperm ds := hus.subperm.trans hp.symm.subperm
    obtain ⟨sorted, hsort, hsub⟩ := sub
    have sum_eq : sorted.sum = j := hsort.sum_eq.trans heq
    have nonempty : sorted ≠ [] := by
      intro hn
      simp [hn] at sum_eq
      omega
    simpa only [sum_eq] using h sorted hsub nonempty

private theorem read_numeral (j : ℕ) :
    Nat.ofDigits 10 (numeral j).reverse = j := by
  by_cases h : j = 0
  · simp [h, numeral, Nat.ofDigits]
  · simp [numeral, h, Nat.ofDigits_digits]

private theorem numeral_nonempty (j : ℕ) : numeral j ≠ [] := by
  by_cases h : j = 0
  · simp [numeral, h]
  · simpa [numeral, h] using (Nat.digits_ne_nil_iff_ne_zero (b := 10)).2 h

/-- Two numbers above a tenth of the upper bound cannot properly prefix one another. -/
private theorem interval_prefix {x y S : ℕ} (hx : S / 10 < x) (hy : y ≤ S)
    (hp : numeral x <+: numeral y) : x = y := by
  obtain ⟨v,hv⟩ := hp
  have he := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) hv
  cases v with
  | nil =>
    simpa [read_numeral] using he
  | cons a tail =>
    simp only [List.reverse_append, Nat.ofDigits_append, List.length_reverse,
      List.length_cons, read_numeral] at he
    have hp : 10 ≤ 10 ^ (tail.length + 1) := by
      rw [pow_succ]
      have ht : 0 < 10 ^ tail.length := by positivity
      omega
    have hb := Nat.mul_le_mul_right x hp
    omega

private theorem start_of_occurrence {j : ℕ} {ds : List ℕ} (hj : numeral j <:+: ds) :
    ∃ i : Fin ds.length, numeral j <+: ds.drop i.val ∧ firstDigit j = ds[i.val] := by
  obtain ⟨p,t,rfl⟩ := hj
  obtain ⟨a,w, hw⟩ := List.exists_cons_of_ne_nil (numeral_nonempty j)
  have hi : p.length < ((p ++ numeral j) ++ t).length := by simp [hw]
  refine ⟨⟨p.length, hi⟩, ?_, ?_⟩
  · simp [List.append_assoc, List.prefix_append]
  · simp [List.append_assoc, firstDigit, hw, List.getElem_append_right]

/-- Charge each required numeral to the digit at the start of its occurrence. -/
theorem substring_weight (ds : List ℕ) (S : ℕ)
    (h : ∀ j ∈ Finset.Icc (S / 10 + 1) S, numeral j <:+: ds) :
    ∑ j ∈ Finset.Icc (S / 10 + 1) S, firstDigit j ≤ ds.sum := by
  classical
  let J := Finset.Icc (S / 10 + 1) S
  choose f hpre hhead using fun j : J => start_of_occurrence (h j j.property)
  have inj : Function.Injective f := by
    intro j k hjk
    have pj := hpre j
    rw [hjk] at pj
    have hj' := Finset.mem_Icc.mp j.property
    have hk' := Finset.mem_Icc.mp k.property
    apply Subtype.ext
    rcases List.prefix_or_prefix_of_prefix pj (hpre k) with h₁ | h₂
    · exact interval_prefix (by omega) hk'.2 h₁
    · exact (interval_prefix (by omega) hj'.2 h₂).symm
  calc
    ∑ j ∈ J, firstDigit j = ∑ j : J, firstDigit j.val := (Finset.sum_coe_sort J _).symm
    _ = ∑ j : J, ds[(f j).val] := Finset.sum_congr rfl (fun j _ => hhead j)
    _ = ∑ i ∈ Finset.univ.image f, ds[i.val] := (Finset.sum_image (fun _ _ _ _ hh => inj hh)).symm
    _ ≤ ∑ i : Fin ds.length, ds[i.val] :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
    _ = ds.sum := by rw [← List.sum_ofFn]; simp

private theorem firstDigit_div_ten (j : ℕ) (hj : 10 ≤ j) :
    firstDigit j = firstDigit (j / 10) := by
  have hn : j ≠ 0 := by omega
  have hq : j / 10 ≠ 0 := by omega
  have hnq : (Nat.digits 10 (j / 10)).reverse ≠ [] := by
    simpa using (Nat.digits_ne_nil_iff_ne_zero.mpr hq : Nat.digits 10 (j / 10) ≠ [])
  unfold firstDigit numeral
  simp only [if_neg hn, if_neg hq]
  conv_lhs => rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.reverse_cons]
  cases he : (Nat.digits 10 (j / 10)).reverse with
  | nil => exact (hnq he).elim
  | cons => rfl

private theorem firstDigit_ge_power_block (d k j : ℕ) (hd : 0 < d)
    (lo : d * 10 ^ k ≤ j) (hi : j < 10 * 10 ^ k) : d ≤ firstDigit j := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at lo hi
    have hn : j ≠ 0 := by omega
    simpa [firstDigit, numeral, hn, Nat.digits_of_lt 10 j hn hi] using lo
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc] at lo hi
    have hp : 0 < d * 10 ^ k := Nat.mul_pos hd (by positivity)
    rw [firstDigit_div_ten j (by omega)]
    apply ih (j / 10) <;> omega

private theorem firstDigit_pos {j : ℕ} (hj : 0 < j) : 1 ≤ firstDigit j := by
  apply firstDigit_ge_power_block 1 (Nat.log 10 j) j (by decide)
  · simpa using Nat.pow_log_le_self 10 (by omega : j ≠ 0)
  · simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) j

/-- An interval of decimal numerals with no proper prefix relations demands more
total leading-digit weight than the integer at its upper endpoint. -/
theorem interval_weight (S : ℕ) (hS : 45 ≤ S) :
    S < ∑ j ∈ Finset.Icc (S / 10 + 1) S, firstDigit j := by
  let A := Finset.Icc (S / 10 + 1) S
  have count_bound (B : Finset ℕ) (sub : B ⊆ A) (many : S / 10 < B.card)
      (large : ∀ j ∈ B, 2 ≤ firstDigit j) : S < ∑ j ∈ A, firstDigit j := by
    have hcard : A.card = S + 1 - (S / 10 + 1) := Nat.card_Icc ..
    have hcount : A.card + B.card ≤ ∑ j ∈ A, firstDigit j := by
      calc
        A.card + B.card = ∑ j ∈ A, (1 + if j ∈ B then 1 else 0 : ℕ) := by
          simp [Finset.sum_add_distrib, Finset.inter_eq_right.mpr sub]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          by_cases hb : j ∈ B
          · simpa [hb] using large j hb
          · have hj' := (Finset.mem_Icc.mp (show j ∈ Finset.Icc _ _ from hj)).1
            simpa [hb] using firstDigit_pos (show 0 < j by omega)
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 10 S = k + 1 := by
    have := Nat.log_pos (by decide : 1 < 10) (show 10 ≤ S by omega)
    exact ⟨Nat.log 10 S - 1, by omega⟩
  let p : ℕ := 10 ^ k
  have hp : 0 < p := by dsimp [p]; positivity
  have low : p * 10 ≤ S := by
    simpa [p, hk, pow_succ] using Nat.pow_log_le_self 10 (by omega : S ≠ 0)
  have high : S < p * 10 * 10 := by
    simpa [p, hk, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) S
  by_cases h : S < 30 * p
  · apply count_bound (Finset.Icc (3 * p) (10 * p - 1))
    · intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Nat.card_Icc]
      omega
    · intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
      apply firstDigit_ge_power_block 2 k j (by decide)
      · change 2 * p ≤ j
        omega
      · change j < 10 * p
        omega
  · apply count_bound (Finset.Icc (20 * p) S)
    · intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, h₂⟩
    · rw [Nat.card_Icc]
      omega
    · intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
      apply firstDigit_ge_power_block 2 (k+1) j (by decide)
      · rw [pow_succ]
        change 2 * (p * 10) ≤ j
        omega
      · rw [pow_succ]
        change j < 10 * (p * 10)
        omega

open scoped List

private theorem closure_small (n : ℕ) (hn : n < 10) : numeral n = [n] := by
  interval_cases n <;> decide

private theorem closure_teen (n : ℕ) (lo : 10 ≤ n) (hi : n ≤ 18) : 1 ∈ numeral n := by
  interval_cases n <;> decide

private theorem closure_pair_order {a b : ℕ} (hne : a ≠ b) :
    ∀ {ds : List ℕ}, a ∈ ds → b ∈ ds → [a,b] <+ ds ∨ [b,a] <+ ds := by
  intro ds ha hb
  induction ds with
  | nil => simp at ha
  | cons c ds ih =>
    rcases List.mem_cons.mp ha with he | ha
    · subst c
      exact Or.inl ((List.singleton_sublist.mpr (List.mem_cons.mp hb |>.resolve_left hne.symm)).cons_cons _)
    rcases List.mem_cons.mp hb with he | hb
    · subst c
      have hatl : a ∈ ds := by simpa [hne] using ha
      exact Or.inr ((List.singleton_sublist.mpr hatl).cons_cons _)
    rcases ih ha hb with h | h
    · exact Or.inl (h.cons _)
    · exact Or.inr (h.cons _)

private theorem closure_sum {ds : List ℕ} (hq : Qualifies ds) {a b : ℕ}
    (h : [a,b] <+ ds) : numeral (a + b) <:+: ds := by
  simpa using hq [a,b] h (by simp)

private theorem closure_distinct {ds : List ℕ} (hq : Qualifies ds) {a b : ℕ}
    (ha : a ∈ ds) (hb : b ∈ ds) (hab : a ≠ b) : numeral (a + b) <:+: ds := by
  rcases closure_pair_order hab ha hb with h | h
  · exact closure_sum hq h
  · simpa [Nat.add_comm] using closure_sum hq h

/-- Pair a maximal digit with a positive digit at a different position. The sum
cannot be a digit of the host, so its decimal expansion starts with one. -/
private theorem closure_one {ds : List ℕ} (hd : ∀ d ∈ ds, d < 10) (hq : Qualifies ds)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hpair : [a,b] <+ ds) : 1 ∈ ds := by
  have had : a ∈ ds := hpair.subset (by simp)
  have hbd : b ∈ ds := hpair.subset (by simp)
  let s := ds.toFinset
  have hs : s.Nonempty := ⟨a, List.mem_toFinset.mpr had⟩
  let m := s.max' hs
  have hm : m ∈ ds := List.mem_toFinset.mp (s.max'_mem hs)
  have hm9 := hd m hm
  have useSum (t : ℕ) (ht : 0 < t) (ht9 : t < 10)
      (h : numeral (m+t) <:+: ds) : 1 ∈ ds := by
    by_cases hlt : m + t < 10
    · rw [closure_small _ hlt] at h
      have hmem : m+t ∈ ds := h.subset (by simp)
      have hle : m+t ≤ m := s.le_max' _ (List.mem_toFinset.mpr hmem)
      omega
    · exact h.subset (closure_teen _ (by omega) (by omega))
  by_cases ham : a = m
  · rw [ham] at hpair
    exact useSum b hb (hd b hbd) (closure_sum hq hpair)
  · exact useSum a ha (hd a had) (closure_distinct hq hm had (Ne.symm ham))

/-- In the presence of a one, an interior digit forces all nonzero digits.
Adding one fills upwards. Adding nine then fills downwards. -/
private theorem closure_full {ds : List ℕ} (hq : Qualifies ds) (h1 : 1 ∈ ds)
    (x : ℕ) (hx : x ∈ ds) (hlo : 2 ≤ x) (hhi : x ≤ 8) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 9 → d ∈ ds := by
  have up (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 8) (h : k ∈ ds) : k + 1 ∈ ds := by
    have hsum := closure_distinct hq h h1 (by omega)
    rw [closure_small _ (by omega)] at hsum
    exact hsum.subset (by simp)
  have above (k : ℕ) (hk : x ≤ k) (hk9 : k ≤ 9) : k ∈ ds := by
    induction k, hk using Nat.le_induction with
    | base => exact hx
    | succ k hk ih => exact up k (by omega) (by omega) (ih (by omega))
  have h9 := above 9 (by omega) (by omega)
  have down (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 8) (h : k ∈ ds) : k-1 ∈ ds := by
    apply (closure_distinct hq h h9 (by omega)).subset
    interval_cases k <;> decide
  have h8 := above 8 (by omega) (by omega)
  have h7 := down 8 (by decide) (by decide) h8
  have h6 := down 7 (by decide) (by decide) h7
  have h5 := down 6 (by decide) (by decide) h6
  have h4 := down 5 (by decide) (by decide) h5
  have h3 := down 4 (by decide) (by decide) h4
  have h2 := down 3 (by decide) (by decide) h3
  intro d lo hi
  interval_cases d <;> assumption

private theorem closure_good_pair {ds : List ℕ} (hd : ∀ d ∈ ds, d < 10)
    (hq : Qualifies ds) (gap : ¬ ∀ d : ℕ, 1 ≤ d → d ≤ 9 → d ∈ ds)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hp : [a,b] <+ ds) :
    (a = 1 ∧ b = 9) ∨ (a = 9 ∧ b = 1) := by
  have h1 := closure_one hd hq ha hb hp
  have endpoints (k : ℕ) (hk : k ∈ ds) (hpos : 0 < k) : k = 1 ∨ k = 9 := by
    have hbound := hd k hk
    by_contra! h
    exact gap (closure_full hq h1 k hk (by omega) (by omega))
  have ha' := endpoints a (hp.subset (by simp)) ha
  have hb' := endpoints b (hp.subset (by simp)) hb
  have hsum := closure_sum hq hp
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · have h2 : 2 ∈ ds := hsum.subset (by decide)
    exact False.elim (gap (closure_full hq h1 2 h2 (by decide) (by decide)))
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · have h8 : 8 ∈ ds := hsum.subset (by decide)
    exact False.elim (gap (closure_full hq h1 8 h8 (by decide) (by decide)))

private theorem closure_filter_sum (ds : List ℕ) : (ds.filter (· != 0)).sum = ds.sum := by
  induction ds with
  | nil => rfl
  | cons c ds ih =>
    by_cases h : c = 0 <;> simp [h, ih]

theorem classify_suffices (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    ((ds.filter (· != 0)).length ≤ 1 ∨
      (((ds.filter (· != 0)) = [1,9] ∨ (ds.filter (· != 0)) = [9,1]) ∧ numeral 10 <:+: ds)) →
    Qualifies ds := by
  intro hosts u hu hnon
  have hsum := closure_filter_sum u
  have hf := hu.filter (· != 0)
  cases hy : u.filter (· != 0) with
  | nil =>
    rw [hy] at hsum
    have hz : u.sum = 0 := hsum.symm
    rw [hz, closure_small 0 (by decide), List.singleton_infix_iff]
    cases u with
    | nil => contradiction
    | cons x xs =>
      have hx : x = 0 := (List.sum_eq_zero_iff_forall_eq_nat.mp hz) x (by simp)
      exact hu.subset (by simp [hx])
  | cons a tail =>
    cases tail with
    | nil =>
      rw [hy] at hsum
      have ha : a ∈ ds := hu.subset (List.mem_filter.mp (hy ▸ (by simp : a ∈ [a]))).1
      have heq : u.sum = a := by simpa using hsum.symm
      rw [heq, closure_small a (hd a ha), List.singleton_infix_iff]
      exact ha
    | cons b t =>
      have hlen := hf.length_le
      rw [hy] at hlen
      simp only [List.length_cons] at hlen
      rcases hosts with hs | ⟨hs, h10⟩
      · omega
      · have hlen2 : (ds.filter (· != 0)).length = 2 := by
          rcases hs with heq | heq <;> rw [heq] <;> rfl
        have heq := hf.eq_of_length_le (by rw [hy, hlen2]; simp)
        rw [heq] at hsum
        rcases hs with h | h <;> rw [h] at hsum <;> simpa [← hsum] using h10

theorem classify_given_gap (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10)
    (gap : ¬ ∀ d : ℕ, 1 ≤ d → d ≤ 9 → d ∈ ds) :
    Qualifies ds ↔ (ds.filter (· != 0)).length ≤ 1 ∨
      (((ds.filter (· != 0)) = [1,9] ∨ (ds.filter (· != 0)) = [9,1]) ∧ numeral 10 <:+: ds) := by
  constructor
  · intro hq
    let xs := ds.filter (· != 0)
    change xs.length ≤ 1 ∨ ((xs = [1,9] ∨ xs = [9,1]) ∧ numeral 10 <:+: ds)
    have hsub : xs <+ ds := List.filter_sublist
    have hpos (a : ℕ) (h : a ∈ xs) : 0 < a := by
      have hne : a ≠ 0 := by simpa using (List.mem_filter.mp h).2
      omega
    have pair (a b : ℕ) (hp : [a,b] <+ xs) : (a = 1 ∧ b = 9) ∨ (a = 9 ∧ b = 1) :=
      closure_good_pair hd hq gap (hpos a (hp.subset (by simp)))
        (hpos b (hp.subset (by simp))) (hp.trans hsub)
    cases hxs : xs with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b t =>
        rw [hxs] at pair hsub
        have hab : [a,b] <+ a :: b :: t := ((List.nil_sublist t).cons_cons b).cons_cons a
        rcases t with _ | ⟨c,t⟩
        · have hp := pair a b hab
          have hf := closure_sum hq (hab.trans hsub)
          rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact Or.inr ⟨by simp, hf⟩
        · have hac : [a,c] <+ a :: b :: c :: t :=
            (((List.nil_sublist t).cons_cons c).cons b).cons_cons a
          have hbc : [b,c] <+ a :: b :: c :: t :=
            (((List.nil_sublist t).cons_cons c).cons_cons b).cons a
          have p := pair a b hab
          have q := pair a c hac
          have r := pair b c hbc
          omega
  · exact classify_suffices ds hd

/-- The full characterization holds even for words that start with zero. -/
theorem classification (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    Qualifies ds ↔ (ds.filter (· != 0)).length ≤ 1 ∨
      ((ds.filter (· != 0) = [1,9] ∨ ds.filter (· != 0) = [9,1]) ∧
        numeral 10 <:+: ds) := by
  constructor
  · intro h
    have gap : ¬ ∀ d : ℕ, 1 ≤ d → d ≤ 9 → d ∈ ds := by
      intro all
      obtain ⟨hS, hall⟩ := full_interval ds hd all h
      apply (Nat.not_lt_of_ge (substring_weight ds ds.sum ?_)) (interval_weight ds.sum hS)
      intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
      exact hall j (by omega) h₂
    exact (classify_given_gap ds hd gap).mp h
  · exact classify_suffices ds hd

theorem decimal_classification (n : ℕ) : Qualifies (numeral n) ↔
    ((numeral n).filter (· != 0)).length ≤ 1 ∨
      ((((numeral n).filter (· != 0)) = [1,9] ∨
        ((numeral n).filter (· != 0)) = [9,1]) ∧ [1,0] <:+: numeral n) := by
  have hd : ∀ d ∈ numeral n, d < 10 := by
    intro d h
    by_cases hn : n = 0
    · simp [numeral, hn] at h
      omega
    · apply Nat.digits_lt_base (by decide : 1 < 10)
      simpa [numeral, hn] using h
  exact classification (numeral n) hd

end OMA.S_oeis_a202272

theorem OMA.solution : type_of% @OMA.S_oeis_a202272.main :=
  OMA.S_oeis_a202272.decimal_classification
