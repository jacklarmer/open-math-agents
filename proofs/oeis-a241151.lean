import OMAStatements.S_oeis_a241151
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Distinct degrees in the integer partition graph

Sean A. Irvine conjectured the partial-sum identity on July 14, 2022.
Clark Kimberling and Peter J. C. Moses introduced the partition graph in 2014.
Sources: https://oeis.org/A241151, https://oeis.org/A241150, https://oeis.org/A097806
OEIS metadata and sequence descriptions are licensed under CC BY-SA 4.0.
Credit: @jacklarmer
Tool: Codex
-/

namespace OMA.S_oeis_a241151

/-- A partition encoded by its number of ones and a multiset of its other parts,
each represented by its size minus two. -/
structure Shape where
  ones : ℕ
  large : Multiset ℕ
  deriving DecidableEq

def weight (p : Shape) : ℕ := p.ones + (p.large.map (fun t => t + 2)).sum

def kinds (p : Shape) : ℕ := p.large.toFinset.card

/-- The weight of the k distinct parts 2, 3, ..., k+1. -/
def baseMass : ℕ → ℕ
  | 0 => 0
  | k+1 => baseMass k + (k+2)

def eligible (n j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => baseMass k + j ≤ n)

/-- Replace an existing part by one and its predecessor. -/
def split (p : Shape) : ℕ → Shape
  | 0 => ⟨p.ones + 2, p.large.erase 0⟩
  | k+1 => ⟨p.ones + 1, k ::ₘ p.large.erase (k+1)⟩

/-- Merge one with an existing part of size `k+2`. -/
def merge (p : Shape) (k : ℕ) : Shape :=
  ⟨p.ones - 1, (k+1) ::ₘ p.large.erase k⟩

def mergeOnes (p : Shape) : Shape := ⟨p.ones - 2, 0 ::ₘ p.large⟩

def neighbors (p : Shape) : Finset Shape :=
  p.large.toFinset.image (split p) ∪
    (if 0 < p.ones then p.large.toFinset.image (merge p) else ∅) ∪
    (if 2 ≤ p.ones then {mergeOnes p} else ∅)

def degree (p : Shape) : ℕ := (neighbors p).card

/-- The sum of squares distinguishes all moves from one partition. -/
private def moment (p : Shape) : ℕ :=
  p.ones + (p.large.map (fun t => (t + 2)^2)).sum

private theorem sumSquares_erase {s : Multiset ℕ} {k : ℕ} (hk : k ∈ s) :
    (k+2)^2 + ((s.erase k).map (fun t => (t+2)^2)).sum =
      (s.map (fun t => (t+2)^2)).sum := by
  simpa only [Multiset.map_cons, Multiset.sum_cons] using
    congrArg (fun a : Multiset ℕ => (a.map (fun t => (t+2)^2)).sum) (Multiset.cons_erase hk)

private theorem split_moment (p : Shape) (k : ℕ) (hk : k ∈ p.large) :
    moment (split p k) + (2*k+2) = moment p := by
  have h := sumSquares_erase hk
  cases k with
  | zero =>
    simp [split, moment] at *
    omega
  | succ k =>
    simp [split, moment, Multiset.map_cons, Multiset.sum_cons] at *
    nlinarith

private theorem merge_moment (p : Shape) (k : ℕ) (hk : k ∈ p.large) (hp : 0 < p.ones) :
    moment (merge p k) = moment p + (2*k+4) := by
  have h := sumSquares_erase hk
  have h1 : p.ones - 1 + 1 = p.ones := by omega
  simp [merge, moment, Multiset.map_cons, Multiset.sum_cons]
  nlinarith

private theorem mergeOnes_moment (p : Shape) (hp : 2 ≤ p.ones) :
    moment (mergeOnes p) = moment p + 2 := by
  simp [mergeOnes, moment]
  omega

private theorem split_card (p : Shape) :
    (p.large.toFinset.image (split p)).card = kinds p := by
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  have h1 := split_moment p a (Multiset.mem_toFinset.mp ha)
  have h2 := split_moment p b (Multiset.mem_toFinset.mp hb)
  rw [heq] at h1
  omega

private theorem merge_card (p : Shape) (hp : 0 < p.ones) :
    (p.large.toFinset.image (merge p)).card = kinds p := by
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  have h1 := merge_moment p a (Multiset.mem_toFinset.mp ha) hp
  have h2 := merge_moment p b (Multiset.mem_toFinset.mp hb) hp
  rw [heq] at h1
  omega

private theorem splits_disjoint_merges (p : Shape) (hp : 0 < p.ones) :
    Disjoint (p.large.toFinset.image (split p)) (p.large.toFinset.image (merge p)) := by
  apply Finset.disjoint_left.mpr
  intro q hsplit hmerge
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hsplit
  obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hmerge
  have h1 := split_moment p a (Multiset.mem_toFinset.mp ha)
  have h2 := merge_moment p b (Multiset.mem_toFinset.mp hb) hp
  rw [heq] at h2
  omega

private theorem merges_disjoint_last (p : Shape) (hp : 2 ≤ p.ones) :
    Disjoint (p.large.toFinset.image (split p) ∪ p.large.toFinset.image (merge p))
        {mergeOnes p} := by
  apply Finset.disjoint_singleton_right.mpr
  intro h
  have hlast := mergeOnes_moment p hp
  rcases Finset.mem_union.mp h with hs | hm
  · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hs
    have h1 := split_moment p a (Multiset.mem_toFinset.mp ha)
    rw [heq] at h1
    omega
  · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hm
    have h1 := merge_moment p a (Multiset.mem_toFinset.mp ha) (by omega)
    rw [heq] at h1
    omega

theorem degree_spec (p : Shape) :
    degree p = if p.ones = 0 then kinds p else if p.ones = 1 then 2*kinds p else 2*kinds p+1 := by
  by_cases h0 : p.ones = 0
  · simp [degree, neighbors, h0, split_card]
  have hp : 0 < p.ones := by omega
  by_cases h1 : p.ones = 1
  · have h2 : ¬ 2 ≤ p.ones := by omega
    simp only [degree, neighbors, if_pos hp, if_neg h2, Finset.union_empty, if_neg h0, if_pos h1]
    rw [Finset.card_union_of_disjoint (splits_disjoint_merges p hp), split_card, merge_card p hp]
    omega
  · have h2 : 2 ≤ p.ones := by omega
    simp only [degree, neighbors, if_pos hp, if_pos h2, if_neg h0, if_neg h1]
    rw [Finset.card_union_of_disjoint (merges_disjoint_last p h2),
      Finset.card_union_of_disjoint (splits_disjoint_merges p hp), split_card, merge_card p hp,
      Finset.card_singleton]
    omega

private theorem mem_neighbors_operations (p q : Shape) :
    q ∈ neighbors p ↔
      (∃ k ∈ p.large, split p k = q) ∨
      (0 < p.ones ∧ ∃ k ∈ p.large, merge p k = q) ∨
      (2 ≤ p.ones ∧ q = mergeOnes p) := by
  by_cases h : 0 < p.ones <;> by_cases h' : 2 ≤ p.ones <;>
    simp [neighbors, h, h', or_assoc, or_comm]

private theorem split_after_merge (p : Shape) (k : ℕ) (hk : k ∈ p.large)
    (hones : 0 < p.ones) : split (merge p k) (k+1) = p := by
  obtain ⟨s, l⟩ := p
  change k ∈ l at hk
  change 0 < s at hones
  simp [split, merge, Multiset.cons_erase hk, Nat.sub_add_cancel (show 1 ≤ s by omega)]

private theorem split_after_mergeOnes (p : Shape) (hones : 2 ≤ p.ones) :
    split (mergeOnes p) 0 = p := by
  obtain ⟨s, l⟩ := p
  simp [split, mergeOnes, Nat.sub_add_cancel hones]

private theorem merge_after_split (p : Shape) (k : ℕ) (hk : k+1 ∈ p.large) :
    merge (split p (k+1)) k = p := by
  obtain ⟨s, l⟩ := p
  simp [split, merge, Multiset.cons_erase hk]

private theorem mergeOnes_after_split (p : Shape) (hk : 0 ∈ p.large) :
    mergeOnes (split p 0) = p := by
  obtain ⟨s, l⟩ := p
  simp [split, mergeOnes, Multiset.cons_erase hk]

/-- The finite neighbor list describes exactly the undirected relation generated by
splitting an existing part of size at least two into its predecessor and one. -/
theorem mem_neighbors_iff_split (p q : Shape) :
    q ∈ neighbors p ↔
      (∃ k ∈ p.large, split p k = q) ∨ (∃ k ∈ q.large, split q k = p) := by
  rw [mem_neighbors_operations]
  constructor
  · rintro (h | ⟨hs, k, hk, rfl⟩ | ⟨hs, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k+1, Multiset.mem_cons_self _ _, split_after_merge p k hk hs⟩
    · exact Or.inr ⟨0, Multiset.mem_cons_self _ _, split_after_mergeOnes p hs⟩
  · rintro (h | ⟨k, hk, rfl⟩)
    · exact Or.inl h
    · cases k with
      | zero => exact Or.inr (Or.inr ⟨by simp [split], (mergeOnes_after_split q hk).symm⟩)
      | succ k =>
        exact Or.inr (Or.inl ⟨by simp [split], k, Multiset.mem_cons_self _ _, merge_after_split q k hk⟩)

theorem neighbor_symmetric {p q : Shape} : q ∈ neighbors p ↔ p ∈ neighbors q := by
  rw [mem_neighbors_iff_split, mem_neighbors_iff_split, or_comm]

theorem notMem_neighbors (p : Shape) : p ∉ neighbors p := by
  intro h
  have noSplit : ¬ ∃ k ∈ p.large, split p k = p := by
    rintro ⟨k, _, hk⟩
    have hcount := congrArg Shape.ones hk
    cases k <;> simp [split] at hcount
  exact ((mem_neighbors_iff_split p p).mp h).elim noSplit noSplit
theorem weight_split (p : Shape) (k : ℕ) (hk : k ∈ p.large) :
    weight (split p k) = weight p := by
  have h := congrArg (fun l : Multiset ℕ => (l.map (fun t => t + 2)).sum) (Multiset.cons_erase hk)
  cases k <;> simp [weight, split] at h ⊢ <;> omega

theorem neighbor_weight {p q : Shape} (h : q ∈ neighbors p) : weight q = weight p := by
  rcases (mem_neighbors_iff_split p q).mp h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact weight_split _ _ hk
  · exact (weight_split _ _ hk).symm

/-- The ordinary positive parts represented by a shape. -/
def partsOfShape (p : Shape) : Multiset ℕ :=
  Multiset.replicate p.ones 1 + p.large.map (fun t => t + 2)

/-- Separate the ones and subtract two from every remaining positive part. -/
def shapeOfParts (s : Multiset ℕ) : Shape :=
  ⟨s.count 1, (s.filter (fun x => 2 ≤ x)).map (fun x => x - 2)⟩

private theorem shapeOfParts_cons_one (s : Multiset ℕ) :
    shapeOfParts (1 ::ₘ s) = ⟨(shapeOfParts s).ones + 1, (shapeOfParts s).large⟩ := by
  simp [shapeOfParts]

private theorem shapeOfParts_cons_large (k : ℕ) (s : Multiset ℕ) :
    shapeOfParts ((k+2) ::ₘ s) = ⟨(shapeOfParts s).ones, k ::ₘ (shapeOfParts s).large⟩ := by
  simp [shapeOfParts, show 2 ≤ k+2 by omega]

theorem partsOfShape_shapeOfParts (s : Multiset ℕ) (hp : ∀ a ∈ s, 0 < a) :
    partsOfShape (shapeOfParts s) = s := by
  induction s using Multiset.induction_on with
  | empty => simp [partsOfShape, shapeOfParts]
  | cons a s ih =>
    have ha := hp a (Multiset.mem_cons_self a s)
    have hh := ih (fun t ht => hp t (Multiset.mem_cons_of_mem ht))
    cases a with
    | zero => omega
    | succ b =>
      cases b with
      | zero =>
        rw [shapeOfParts_cons_one]
        simpa [partsOfShape, Multiset.replicate_succ, Multiset.cons_add] using congrArg (fun l => 1 ::ₘ l) hh
      | succ k =>
        rw [shapeOfParts_cons_large]
        simpa [partsOfShape, Multiset.add_cons] using congrArg (fun l => (k+2) ::ₘ l) hh

theorem shapeOfParts_partsOfShape (p : Shape) : shapeOfParts (partsOfShape p) = p := by
  obtain ⟨r, s⟩ := p
  induction s using Multiset.induction_on with
  | empty =>
    induction r with
    | zero => simp [partsOfShape, shapeOfParts]
    | succ k ih =>
      change shapeOfParts (Multiset.replicate (k+1) 1 + (0 : Multiset ℕ).map _) = _
      simp only [Multiset.map_zero, add_zero, Multiset.replicate_succ, shapeOfParts_cons_one]
      simpa [partsOfShape] using congrArg (fun p : Shape => Shape.mk (p.ones+1) p.large) ih
  | cons k s ih =>
    change shapeOfParts (Multiset.replicate r 1 + (k ::ₘ s).map _) = _
    simp only [Multiset.map_cons, Multiset.add_cons, shapeOfParts_cons_large]
    simpa [partsOfShape] using congrArg (fun p : Shape => Shape.mk p.ones (k ::ₘ p.large)) ih

theorem partsOfShape_sum (p : Shape) : (partsOfShape p).sum = weight p := by
  simp [partsOfShape, weight]

theorem partsOfShape_pos (p : Shape) {a : ℕ} (h : a ∈ partsOfShape p) : 0 < a := by
  rcases Multiset.mem_add.mp h with h | h
  · have ha := Multiset.eq_of_mem_replicate h
    omega
  · rcases Multiset.mem_map.mp h with ⟨t, _, rfl⟩
    omega

/-- Shapes of weight n and ordinary partitions of n describe the same vertices. -/
def partitionEquiv (n : ℕ) : {p : Shape // weight p = n} ≃ Nat.Partition n where
  toFun p := ⟨partsOfShape p.val, partsOfShape_pos p.val, (partsOfShape_sum p.val).trans p.property⟩
  invFun p := ⟨shapeOfParts p.parts, by
    rw [← partsOfShape_sum, partsOfShape_shapeOfParts _ (fun _ h => p.parts_pos h), p.parts_sum]⟩
  left_inv p := Subtype.ext (shapeOfParts_partsOfShape p.val)
  right_inv p := Nat.Partition.ext (partsOfShape_shapeOfParts _ (fun _ h => p.parts_pos h))

private def splitRest (a : Shape) (k : ℕ) : Multiset ℕ :=
  Multiset.replicate a.ones 1 + (a.large.erase k).map (fun t => t + 2)

private theorem parts_with_selected (a : Shape) (k : ℕ) (hk : k ∈ a.large) :
    partsOfShape a = (k+2) ::ₘ splitRest a k := by
  calc
    partsOfShape a = Multiset.replicate a.ones 1 +
        (k ::ₘ a.large.erase k).map (fun t => t + 2) :=
      congrArg (fun l : Multiset ℕ =>
        Multiset.replicate a.ones 1 + l.map (fun t => t + 2)) (Multiset.cons_erase hk).symm
    _ = _ := by simp [splitRest, Multiset.add_cons]

private theorem parts_split (a : Shape) (k : ℕ) :
    partsOfShape (split a k) = 1 ::ₘ (k+1) ::ₘ splitRest a k := by
  cases k <;> simp [split, partsOfShape, splitRest, Multiset.replicate_succ,
    Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]

/-- The encoded split is precisely the ordinary substitution on multisets of parts. -/
theorem rawSplit_iff (a b : Shape) :
    rawSplit (partsOfShape a) (partsOfShape b) ↔ ∃ k ∈ a.large, split a k = b := by
  constructor
  · rintro ⟨k, rest, ha, hb⟩
    have hm : k+2 ∈ partsOfShape a := by rw [ha]; simp
    have hk : k ∈ a.large := by
      rcases Multiset.mem_add.mp hm with h | h
      · have := Multiset.eq_of_mem_replicate h
        omega
      · rcases Multiset.mem_map.mp h with ⟨x, hx, he⟩
        have : x = k := by omega
        simpa [this] using hx
    have hr := (Multiset.cons_inj_right (k+2)).mp ((parts_with_selected a k hk).symm.trans ha)
    refine ⟨k, hk, ?_⟩
    have he : partsOfShape (split a k) = partsOfShape b := by rw [parts_split, hr, hb]
    simpa only [shapeOfParts_partsOfShape] using congrArg shapeOfParts he
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, splitRest a k, parts_with_selected a k hk, parts_split a k⟩

private theorem baseMass_le_sum (s : Finset ℕ) :
    baseMass s.card ≤ ∑ x ∈ s, (x+2) := by
  induction s using Finset.induction_on_max with
  | empty => simp [baseMass]
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => (Nat.lt_irrefl a) (ha a h)
    have hs : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (ha x hx)
    have hcard : s.card ≤ a := by simpa using Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem hnot, baseMass, Finset.sum_insert hnot]
    omega

private theorem sum_support_le (m : Multiset ℕ) :
    (∑ x ∈ m.toFinset, (x+2)) ≤ (m.map (fun t => t+2)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    by_cases ha : a ∈ m.toFinset
    · simp only [Multiset.toFinset_cons, Finset.insert_eq_of_mem ha,
        Multiset.map_cons, Multiset.sum_cons]
      omega
    · simp only [Multiset.toFinset_cons, Finset.sum_insert ha,
        Multiset.map_cons, Multiset.sum_cons]
      omega

theorem weight_lower (p : Shape) : p.ones + baseMass (kinds p) ≤ weight p := by
  exact Nat.add_le_add_left ((baseMass_le_sum _).trans (sum_support_le p.large)) _

private theorem range_mass (k : ℕ) :
    ((Multiset.range k).map (fun t => t+2)).sum = baseMass k := by
  induction k with
  | zero => simp [baseMass]
  | succ k ih => simp [Multiset.range_succ, baseMass, ih, Nat.add_comm]

theorem exists_shape_mass {k s n : ℕ} (hk : 0 < k) (hn : s + baseMass k ≤ n) :
    ∃ p : Shape, weight p = n ∧ p.ones = s ∧ kinds p = k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let a := j + (n - (s + baseMass (j+1)))
  have ha : a ∉ Finset.range j := by simp [a]
  refine ⟨⟨s, a ::ₘ Multiset.range j⟩, ?_, rfl, ?_⟩
  · simp only [weight, Multiset.map_cons, Multiset.sum_cons, range_mass]
    dsimp [a]
    simp only [baseMass] at hn ⊢
    omega
  · simp [kinds, ha]

/-- Every distinct degree in the source graph is realized by a partition of weight n. -/
def degreeValues (D : Shape → ℕ) (n : ℕ) : Set ℕ :=
  {d | ∃ p : Shape, weight p = n ∧ D p = d}

private theorem baseMass_ge (k : ℕ) : k ≤ baseMass k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [baseMass]; omega

private theorem baseMass_mono : Monotone baseMass := by
  apply monotone_nat_of_le_succ
  intro k
  simp [baseMass]

private theorem weight_eq_ones_of_no_kinds {p : Shape} (h : kinds p = 0) : weight p = p.ones := by
  have h0 : p.large = 0 := by simpa [kinds] using h
  simp [weight, h0]

private def spectrum (n : ℕ) : Finset ℕ :=
  insert 1 (((eligible n 1).image (fun k => 2*k)) ∪
    ((eligible n 2).image (fun k => 2*k+1)))

private theorem mem_eligible_iff {n j k : ℕ} :
    k ∈ eligible n j ↔ 0 < k ∧ baseMass k + j ≤ n := by
  have hm := baseMass_ge k
  simp only [eligible, Finset.mem_filter, Finset.mem_Icc]
  omega

private theorem mem_spectrum_iff {d n : ℕ} :
    d ∈ spectrum n ↔ d = 1 ∨
      (∃ k, 0 < k ∧ baseMass k + 1 ≤ n ∧ d = 2*k) ∨
      (∃ k, 0 < k ∧ baseMass k + 2 ≤ n ∧ d = 2*k+1) := by
  simp only [spectrum, Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_eligible_iff]
  grind

private theorem zero_ones_degree_mem {s n : ℕ} (hs : 1 ≤ s) (hm : baseMass s ≤ n) :
    s ∈ spectrum n := by
  apply mem_spectrum_iff.mpr
  by_cases hs1 : s = 1
  · exact Or.inl hs1
  have hlt : s/2+1 ≤ s := by omega
  have hb := baseMass_mono hlt
  rw [baseMass] at hb
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · exact Or.inr (Or.inl ⟨s/2, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨s/2, by omega, by omega, by omega⟩)

theorem spectrum_realization (D : Shape → ℕ)
    (degree_spec : ∀ p, D p = if p.ones = 0 then kinds p else
      if p.ones = 1 then 2*kinds p else 2*kinds p + 1)
    (weight_lower : ∀ p, p.ones + baseMass (kinds p) ≤ weight p)
    (exists_shape_mass : ∀ {k s n : ℕ}, 0 < k → s + baseMass k ≤ n →
       ∃ p : Shape, weight p = n ∧ p.ones = s ∧ kinds p = k)
    {n : ℕ} (hn : 2 ≤ n) : degreeValues D n = (spectrum n : Set ℕ) := by
  ext d
  constructor
  · rintro ⟨p, hw, rfl⟩
    change D p ∈ spectrum n
    rw [degree_spec]
    have hb := weight_lower p
    rw [hw] at hb
    by_cases hz : p.ones = 0
    · rw [if_pos hz]
      apply zero_ones_degree_mem
      · by_contra! h
        have hw0 := weight_eq_ones_of_no_kinds (show kinds p = 0 by omega)
        omega
      · omega
    rw [if_neg hz]
    by_cases hone : p.ones = 1
    · rw [if_pos hone]
      apply mem_spectrum_iff.mpr
      right; left; refine ⟨kinds p, ?_, by omega, rfl⟩
      by_contra! h
      have hw1 := weight_eq_ones_of_no_kinds (show kinds p = 0 by omega)
      omega
    rw [if_neg hone]
    apply mem_spectrum_iff.mpr
    by_cases hk : kinds p = 0
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr ⟨kinds p, by omega, by omega, rfl⟩)
  · intro hd
    rcases mem_spectrum_iff.mp hd with rfl | ⟨k, hk, hm, rfl⟩ | ⟨k, hk, hm, rfl⟩
    · refine ⟨⟨n, 0⟩, by simp [weight], ?_⟩
      simp [degree_spec, kinds, show n ≠ 0 by omega, show n ≠ 1 by omega]
    · obtain ⟨p, hw, hs, hkind⟩ := exists_shape_mass (k := k) (s := 1) (n := n) hk (by omega)
      exact ⟨p, hw, by simp [degree_spec, hs, hkind]⟩
    · obtain ⟨p, hw, hs, hkind⟩ := exists_shape_mass (k := k) (s := 2) (n := n) hk (by omega)
      exact ⟨p, hw, by simp [degree_spec, hs, hkind]⟩

private theorem spectrum_card (n : ℕ) :
    (spectrum n).card = 1 + (eligible n 1).card + (eligible n 2).card := by
  let ev := (eligible n 1).image (fun k => 2*k)
  let od := (eligible n 2).image (fun k => 2*k+1)
  have he : (1 : ℕ) ∉ ev := by
    intro h
    obtain ⟨k, _, hh⟩ := Finset.mem_image.mp h
    omega
  have ho : (1 : ℕ) ∉ od := by
    intro h
    obtain ⟨k, hk, hh⟩ := Finset.mem_image.mp h
    have := (mem_eligible_iff.mp hk).1
    omega
  have hdis : Disjoint ev od := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    omega
  have hev : ev.card = (eligible n 1).card := Finset.card_image_of_injective _ (by intro a b h; dsimp only at h; omega)
  have hod : od.card = (eligible n 2).card := Finset.card_image_of_injective _ (by intro a b h; dsimp only at h; omega)
  change (insert 1 (ev ∪ od)).card = _
  rw [Finset.card_insert_of_notMem (by simpa using And.intro he ho), Finset.card_union_of_disjoint hdis, hev, hod]
  omega

theorem cardinal_degrees_formula (D : Shape → ℕ)
    (degree_spec : ∀ p, D p = if p.ones = 0 then kinds p else
      if p.ones = 1 then 2*kinds p else 2*kinds p + 1)
    (weight_lower : ∀ p, p.ones + baseMass (kinds p) ≤ weight p)
    (exists_shape_mass : ∀ {k s n : ℕ}, 0 < k → s + baseMass k ≤ n →
      ∃ p : Shape, weight p = n ∧ p.ones = s ∧ kinds p = k)
    {n : ℕ} (hn : 2 ≤ n) : (degreeValues D n).ncard =
      1 + (eligible n 1).card + (eligible n 2).card := by
  rw [spectrum_realization D degree_spec weight_lower exists_shape_mass hn, Set.ncard_coe_finset,
    spectrum_card]

theorem riordanStart_ge (r : ℕ) : r ≤ riordanStart r := by
  induction r with
  | zero => simp [riordanStart]
  | succ r ih => simp only [riordanStart]; omega

theorem riordanRow_beyond {n r : ℕ} (hr : n < r) : riordanRow n r = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  have := riordanStart_ge r
  simp [show ¬riordanStart r + c + 2 ≤ n by omega]

private theorem baseMass_eq_rowEnd (r : ℕ) : baseMass r = riordanStart r + r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [baseMass, riordanStart, ih]; omega

private theorem riordanRow_pos (n r : ℕ) (hr : 0 < r) :
    riordanRow n r =
    (if baseMass r + 1 ≤ n then 1 else 0) +
    (if baseMass r + 2 ≤ n then 1 else 0) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  unfold riordanRow
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : (∑ c ∈ Finset.range j,
      if riordanStart (j+1) + c + 2 ≤ n then riordanEntry (j+1) c else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    have hc' := Finset.mem_range.mp hc
    simp [riordanEntry, show c ≠ j+1 by omega, show c ≠ j by omega]
  rw [hzero, zero_add, baseMass_eq_rowEnd]
  have hfirst : riordanStart (j+1) + j + 2 = riordanStart (j+1) + (j+1) + 1 := by omega
  simp [riordanEntry, hfirst]

theorem riordanPartialSum_eq {n : ℕ} (hn : 2 ≤ n) :
    riordanPartialSum n = 1 + (eligible n 1).card + (eligible n 2).card := by
  have hzero : riordanRow n 0 = 1 := by simp [riordanRow, riordanStart, riordanEntry, hn]
  unfold riordanPartialSum
  rw [hzero]
  have hrows := Finset.sum_congr (s₁ := Finset.Icc 1 n) rfl
    (fun r hr => riordanRow_pos n r (Finset.mem_Icc.mp hr).1)
  rw [hrows, Finset.sum_add_distrib]
  simp [eligible, Nat.add_assoc]

private theorem adj_iff_shape_neighbors {n : ℕ} {p q : Nat.Partition n} :
    (partitionGraph n).Adj p q ↔ ((partitionEquiv n).symm q).1 ∈
      neighbors ((partitionEquiv n).symm p).1 := by
  change (rawSplit p.parts q.parts ∨ rawSplit q.parts p.parts) ↔ _
  rw [mem_neighbors_iff_split, ← rawSplit_iff, ← rawSplit_iff]
  change _ ↔ (rawSplit (partsOfShape (shapeOfParts p.parts)) (partsOfShape (shapeOfParts q.parts)) ∨
    rawSplit (partsOfShape (shapeOfParts q.parts)) (partsOfShape (shapeOfParts p.parts)))
  rw [partsOfShape_shapeOfParts _ (fun _ h => p.parts_pos h),
    partsOfShape_shapeOfParts _ (fun _ h => q.parts_pos h)]

private theorem graphDegree_eq {n : ℕ} (p : Nat.Partition n) :
    graphDegree p = degree ((partitionEquiv n).symm p).1 := by
  classical
  change ((partitionGraph n).neighborFinset p).card = (neighbors _).card
  apply Finset.card_bij (fun q _ => ((partitionEquiv n).symm q).1)
  · intro q hq
    exact adj_iff_shape_neighbors.mp (((partitionGraph n).mem_neighborFinset p q).mp hq)
  · intro q _ r _ h
    exact (partitionEquiv n).symm.injective (Subtype.ext h)
  · intro s hs
    let q : {t : Shape // weight t = n} :=
      ⟨s, (neighbor_weight hs).trans ((partitionEquiv n).symm p).2⟩
    refine ⟨partitionEquiv n q, ?_, ?_⟩
    · apply ((partitionGraph n).mem_neighborFinset p _).mpr
      apply adj_iff_shape_neighbors.mpr
      simpa [q] using hs
    · simp [q]

/-- Sean A. Irvine's A241151 conjecture. For every n ≥ 2, the number of
distinct degrees of the actual partition graph equals the sum of the first
n-1 entries of A097806, the row-wise reading of the Riordan array (1+x,1). -/
theorem oeis_a241151 (n : ℕ) (hn : 2 ≤ n) :
    (Set.range (@graphDegree n)).ncard = riordanPartialSum n := by
  have hset : Set.range (@graphDegree n) = degreeValues degree n := by
    ext d
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨((partitionEquiv n).symm p).1, ((partitionEquiv n).symm p).2, (graphDegree_eq p).symm⟩
    · rintro ⟨p, hw, rfl⟩
      refine ⟨partitionEquiv n ⟨p, hw⟩, ?_⟩
      simp [graphDegree_eq]
  rw [hset, cardinal_degrees_formula degree degree_spec weight_lower exists_shape_mass hn,
    riordanPartialSum_eq hn]

end OMA.S_oeis_a241151

theorem OMA.solution : type_of% @OMA.S_oeis_a241151.main :=
  OMA.S_oeis_a241151.oeis_a241151
