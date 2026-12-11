import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import OMAReductions.R_oeis_a260946_R1

/-!
# A260946. A counterexample to reduction R1, hypothesis H2

For `p = 12437` and `q = 3109`, H2 requires the subgroup hits multiplied
by `3109` to be at most twice the total number of triangles. Euclid's
parametrization bounds the total by `15958`. Eleven explicit hits give
`3109 * 11 > 2 * 15958`. The final theorem refutes the registered H2.
-/

namespace A260946

private theorem oddLeg {x y z : ℤ} (h : PythagoreanTriple x y z)
    (hco : Int.gcd x y = 1) (ho : x % 2 = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ m n : ℕ, n < m ∧ 0 < n ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      z = ((m ^ 2 + n ^ 2 : ℕ) : ℤ) ∧
      x = ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ∧ y = ((2 * m * n : ℕ) : ℤ) := by
  obtain ⟨m, n, ex, ey, ez, hcop, hp, hm⟩ :=
    PythagoreanTriple.coprime_classification' h hco ho hz
  have hn : 0 < n := by
    by_contra! hn
    have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * m by omega) hn
    omega
  have hnm : n < m := by
    by_contra! hnm
    have hsq := mul_self_le_mul_self hm hnm
    nlinarith
  lift m to ℕ using hm
  lift n to ℕ using hn.le
  have hlt : n < m := by exact_mod_cast hnm
  have hnpos : 0 < n := by exact_mod_cast hn
  have hs : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hlt.le 2
  refine ⟨m, n, hlt, hnpos, hcop, ?_, ?_, ?_, ?_⟩
  · rcases hp with ⟨hm, hn⟩ | ⟨hm, hn⟩ <;> omega
  · exact_mod_cast ez
  · simpa [Nat.cast_sub hs] using ex
  · exact_mod_cast ey

private theorem primitive {x y z : ℤ} (h : PythagoreanTriple x y z)
    (hco : Int.gcd x y = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ m n : ℕ, n < m ∧ 0 < n ∧ Nat.Coprime m n ∧ m % 2 ≠ n % 2 ∧
      z = ((m ^ 2 + n ^ 2 : ℕ) : ℤ) ∧
      ((x = ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ∧ y = ((2 * m * n : ℕ) : ℤ)) ∨
       (y = ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ∧ x = ((2 * m * n : ℕ) : ℤ))) := by
  rcases h.even_odd_of_coprime hco with hpar | hpar
  · obtain ⟨m, n, hnm, hn, co, par, ez, ey, ex⟩ :=
      oddLeg h.symm (by rwa [Int.gcd_comm]) hpar.2 hy hx hz
    exact ⟨m, n, hnm, hn, co, par, ez, Or.inr ⟨ey, ex⟩⟩
  · obtain ⟨m, n, hnm, hn, co, par, ez, ex, ey⟩ :=
      oddLeg h hco hpar.1 hx hy hz
    exact ⟨m, n, hnm, hn, co, par, ez, Or.inl ⟨ex, ey⟩⟩

theorem param {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (h : a ^ 2 + b ^ 2 = c ^ 2) (hc : c < 12437) :
    ∃ m n k : ℕ, n < m ∧ 0 < n ∧ m < 112 ∧ Nat.Coprime m n ∧
      m % 2 ≠ n % 2 ∧ 0 < k ∧ k * (m ^ 2 + n ^ 2) = c ∧
      a = min (k * (m ^ 2 - n ^ 2)) (k * (2 * m * n)) ∧
      b = max (k * (m ^ 2 - n ^ 2)) (k * (2 * m * n)) := by
  have ab : PythagoreanTriple (a : ℤ) b c := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa only [sq] using h : a*a+b*b=c*c)
  let k := Int.gcd (a : ℤ) b
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hzero
    obtain ⟨az, _⟩ := Int.gcd_eq_zero_iff.mp hzero
    omega
  have posk : 0 < (k : ℤ) := by exact_mod_cast hk
  have recovery (q : ℕ) (d : (k : ℤ) ∣ (q : ℤ)) :
      (k : ℤ) * ((q : ℤ) / k) = (q : ℤ) := Int.mul_ediv_cancel' d
  have qa := recovery a (Int.gcd_dvd_left ..)
  have qb := recovery b (Int.gcd_dvd_right ..)
  have qc := recovery c ab.gcd_dvd
  have positive (q : ℕ) (hq : 0 < q) (eqn : (k : ℤ) * ((q : ℤ) / k) = (q : ℤ)) :
      0 < (q : ℤ) / k := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos posk.le hn
    omega
  have pc : 0 < c := by nlinarith
  obtain ⟨m, n, hnm, hn, co, parity, ez, legs⟩ :=
    primitive ab.normalize (Int.gcd_div_gcd_div_gcd hk)
      (positive a ha qa) (positive b (ha.trans hab) qb) (positive c pc qc)
  have scaled (q r : ℕ) (qr : (q : ℤ) / k = (r : ℤ))
      (eqn : (k : ℤ) * ((q : ℤ) / k) = (q : ℤ)) : k*r=q := by
    rw [qr] at eqn
    exact_mod_cast eqn
  have hip := scaled c _ ez qc
  have below : m < 112 := by
    by_contra! hh
    have hs := Nat.pow_le_pow_left hh 2
    have hl := Nat.le_mul_of_pos_left (m^2+n^2) hk
    norm_num at hs
    omega
  refine ⟨m, n, k, hnm, hn, below, co, parity, hk, hip, ?_⟩
  rcases legs with ⟨xa, yb⟩ | ⟨yb, xa⟩
  · have leq := scaled a _ xa qa
    have req := scaled b _ yb qb
    rw [leq, req, min_eq_left hab.le, max_eq_right hab.le]
    exact ⟨rfl, rfl⟩
  · have leq := scaled b _ yb qb
    have req := scaled a _ xa qa
    rw [leq, req, min_eq_right hab.le, max_eq_left hab.le]
    exact ⟨rfl, rfl⟩

end A260946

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

namespace A260946

open Finset

def powerHit (p e : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod p)^e = 1

instance (p e : ℕ) (t : ℕ × ℕ × ℕ) : Decidable (powerHit p e t) :=
  inferInstanceAs (Decidable ((_ : ZMod p) = _))

def subgroupHits (p e : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triples p).filter (powerHit p e)

private def witnesses : Finset (ℕ × ℕ × ℕ) :=
  {(310,744,806), (585,4368,4407), (900,1088,1412), (1080,5346,5454),
   (1545,5192,5417), (1608,9581,9715), (2553,5896,6425), (2700,7257,7743),
   (2754,3672,4590), (3332,7749,8435), (3724,9243,9965)}

private theorem witness_count : witnesses.card = 11 := by decide +kernel

private theorem witness_test : ∀ t ∈ witnesses,
    (t.1 < 12437 ∧ t.2.1 < 12437 ∧ t.2.2 < 12437) ∧
    (0 < t.1 ∧ t.1 < t.2.1 ∧ t.1^2 + t.2.1^2 = t.2.2^2) ∧ powerHit 12437 4 t := by
  decide +kernel

private theorem mem_triples_of_bounds {p : ℕ} {t : ℕ × ℕ × ℕ}
    (bounds : t.1 < p ∧ t.2.1 < p ∧ t.2.2 < p)
    (triangle : 0 < t.1 ∧ t.1 < t.2.1 ∧ t.1^2 + t.2.1^2 = t.2.2^2) :
    t ∈ triples p := by
  unfold triples
  apply mem_filter.mpr
  exact ⟨by simpa only [mem_product, mem_range] using bounds, triangle⟩

attribute [local irreducible] triples witnesses

private theorem witness_in {t : ℕ × ℕ × ℕ} (ht : t ∈ witnesses) :
    t ∈ subgroupHits 12437 4 := by
  have h := witness_test t ht
  unfold subgroupHits
  exact mem_filter.mpr ⟨mem_triples_of_bounds (p := 12437) (t := t) h.1 h.2.1, h.2.2⟩

theorem eleven_hits : 11 ≤ (subgroupHits 12437 4).card :=
  witness_count.symm.le.trans (card_le_card (fun _ ht => witness_in ht))

end A260946

private theorem subgroup_bound (hyp : OMA.R_oeis_a260946_R1.H2)
    (p : ℕ) (hp : p.Prime) (large : 500 < p) (half : ¬ (p/2).Prime)
    (q : ℕ) (mem : q ∈ (p-1).primeFactors)
    (cutoff : 8*(p-1).primeFactors.card*((p-1).primeFactors.card+1) < q)
    (e : ℕ) (exponent : (p-1)/q = e) :
    q * (A260946.subgroupHits p e).card ≤
        2 * (A260946.triples p).card := by
  subst e
  exact hyp p hp large half q mem cutoff

attribute [local irreducible] A260946.triples A260946.subgroupHits

private theorem prime_p : Nat.Prime 12437 := by norm_num

private theorem composite_half : ¬ Nat.Prime (12437 / 2) := by norm_num

set_option maxRecDepth 50000 in
private theorem prime_factors : (12437 - 1 : ℕ).primeFactors = {2, 3109} := by decide +kernel

private theorem q_mem : 3109 ∈ (12437 - 1 : ℕ).primeFactors := by rw [prime_factors]; decide

private theorem q_large :
    8*((12437-1 : ℕ).primeFactors.card)*((12437-1 : ℕ).primeFactors.card+1) < 3109 := by
  rw [prime_factors]
  decide

private theorem incompatible (h t : ℕ) (hits : 11 ≤ h) (total : t ≤ 15958)
    (upper : 3109*h ≤ 2*t) : False := by
  omega

theorem OMA.disproof (hyp : OMA.R_oeis_a260946_R1.H2) : False :=
  incompatible _ _ A260946.eleven_hits A260946.bound_triples
    (subgroup_bound hyp 12437 prime_p (by decide) composite_half 3109 q_mem q_large 4 (by decide))

example : ¬ OMA.R_oeis_a260946_R1.H2 := OMA.disproof

#print axioms OMA.disproof
