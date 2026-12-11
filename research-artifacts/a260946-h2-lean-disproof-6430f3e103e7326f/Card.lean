import Param

namespace A260946

open Finset

def triples (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range p) ×ˢ ((range p) ×ˢ (range p))).filter (fun t =>
    0 < t.1 ∧ t.1 < t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2)

private def parameterTriple (m n k : ℕ) : ℕ × ℕ × ℕ :=
  (min (k * (m^2 - n^2)) (k * (2*m*n)),
   max (k * (m^2 - n^2)) (k * (2*m*n)), k * (m^2+n^2))

private def admissible (m : ℕ) : Finset ℕ :=
  (range m).filter (fun n => 0 < n ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2)

private def multiplicity (m n : ℕ) : ℕ := 12436 / (m^2+n^2)

private def entries (m n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (multiplicity m n)).image (fun j => parameterTriple m n (j+1))

private def allEntries : Finset (ℕ × ℕ × ℕ) :=
  (range 112).biUnion (fun m => (admissible m).biUnion (entries m))

attribute [local irreducible] allEntries entries admissible

private theorem triple_bounds {p a b c : ℕ} (ht : (a,b,c) ∈ triples p) :
    c < p ∧ 0 < a ∧ a < b ∧ a^2+b^2=c^2 := by
  unfold triples at ht
  have hf := mem_filter.mp ht
  have hbc : (b,c) ∈ (range p) ×ˢ (range p) := (mem_product.mp hf.1).2
  exact ⟨mem_range.mp (mem_product.mp hbc).2, hf.2⟩

private theorem triples_subset_entries {p : ℕ} (hp : p ≤ 12437) : triples p ⊆ allEntries := by
  change ∀ ⦃t : ℕ × ℕ × ℕ⦄, t ∈ triples p → t ∈ allEntries
  rintro ⟨a, b, c⟩ ht
  obtain ⟨hc, ha, hab, heq⟩ := triple_bounds (p := p) (a := a) (b := b) (c := c) ht
  have hc' := lt_of_lt_of_le hc hp
  obtain ⟨m, n, k, hnm, hn, hm, hcop, hpar, hk, hz, hmin, hmax⟩ :=
    param ha hab heq hc'
  have hpos : 0 < m^2+n^2 := by positivity
  have hdiv : k ≤ multiplicity m n := by
    apply (Nat.le_div_iff_mul_le hpos).2
    omega
  unfold allEntries
  apply mem_biUnion.mpr
  refine ⟨m, mem_range.mpr hm, mem_biUnion.mpr ⟨n, ?_, ?_⟩⟩
  · unfold admissible
    exact mem_filter.mpr ⟨mem_range.mpr hnm, hn, hcop, hpar⟩
  · unfold entries
    apply mem_image.mpr
    refine ⟨k-1, mem_range.mpr (by omega), ?_⟩
    rw [show k-1+1 = k by omega]
    exact Prod.ext hmin.symm (Prod.ext hmax.symm hz)

private theorem card_entries_le (m n : ℕ) :
    (entries m n).card ≤ multiplicity m n := by
  unfold entries
  exact card_image_le.trans (card_range (multiplicity m n)).le

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parameter_count :
    ∑ m ∈ range 112, ∑ n ∈ admissible m, multiplicity m n = 15958 := by
  decide +kernel

theorem bound_triples : (triples 12437).card ≤ 15958 := by
  calc (triples 12437).card ≤ allEntries.card := card_le_card (triples_subset_entries (p := 12437) le_rfl)
    _ ≤ ∑ m ∈ range 112, ((admissible m).biUnion (entries m)).card := by
      unfold allEntries
      exact card_biUnion_le
    _ ≤ ∑ m ∈ range 112, ∑ n ∈ admissible m, multiplicity m n := by
      apply sum_le_sum
      intro m _
      exact card_biUnion_le.trans (sum_le_sum (fun n _ => card_entries_le m n))
    _ = 15958 := parameter_count

end A260946

#print axioms A260946.bound_triples
