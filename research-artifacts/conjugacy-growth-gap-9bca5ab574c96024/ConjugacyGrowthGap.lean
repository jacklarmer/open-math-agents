import OMAReductions.R_arxiv_2610_37334_R1
import Mathlib

/-!
# A linear lower bound for rational cumulative conjugacy growth

The registered statement defines the cumulative coefficients. The ancestor reduction
by @pmaster supplies the word representation lemmas used below.
-/

/-! ## Denominator normalization -/

section

namespace ConjugacyRationalSeries

/-- Cancel common factors of X until the denominator of a rational power series
has a nonzero constant coefficient. -/
theorem normalize_denominator {p q : Polynomial ℚ} {F : PowerSeries ℚ}
    (hq : q ≠ 0)
    (h : algebraMap (Polynomial ℚ) (PowerSeries ℚ) q * F =
      algebraMap (Polynomial ℚ) (PowerSeries ℚ) p) :
    ∃ p' q' : Polynomial ℚ, q'.coeff 0 ≠ 0 ∧
      algebraMap (Polynomial ℚ) (PowerSeries ℚ) q' * F =
        algebraMap (Polynomial ℚ) (PowerSeries ℚ) p' := by
  by_cases hq0 : q.coeff 0 = 0
  · have cast_eq (r : Polynomial ℚ) :
        algebraMap (Polynomial ℚ) (PowerSeries ℚ) r = (r : PowerSeries ℚ) := by
      rw [PowerSeries.algebraMap_apply']
      simp
    have hp0 : p.coeff 0 = 0 := by
      have hc := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
      simpa only [cast_eq, map_mul, Polynomial.constantCoeff_coe, hq0, zero_mul] using hc.symm
    have qX : Polynomial.X * q.divX = q := by
      simpa [hq0] using Polynomial.X_mul_divX_add q
    have pX : Polynomial.X * p.divX = p := by
      simpa [hp0] using Polynomial.X_mul_divX_add p
    have hq' : q.divX ≠ 0 := fun hz => hq (by simpa [hz] using qX.symm)
    have hX : algebraMap (Polynomial ℚ) (PowerSeries ℚ) Polynomial.X ≠ 0 := by
      rw [cast_eq, Polynomial.coe_X]
      exact PowerSeries.X_ne_zero
    apply normalize_denominator (p := p.divX) (q := q.divX) hq'
    apply mul_left_cancel₀ hX
    rw [← mul_assoc, ← map_mul, ← map_mul, qX, pX]
    exact h
  · exact ⟨p, q, hq0, h⟩
termination_by q.degree
decreasing_by exact Polynomial.degree_divX_lt hq

end ConjugacyRationalSeries

end

/-! ## Recurrences for rational coefficients -/

section

namespace ConjugacyRationalSeries

/-- Coefficients of a polynomial embedded into formal series. The registered R1
reduction proves this as `coeff_algebraMap` with the same two rewrites. -/
private theorem coeff_polynomial (p : Polynomial ℚ) (n : ℕ) :
    PowerSeries.coeff n (algebraMap (Polynomial ℚ) (PowerSeries ℚ) p) = p.coeff n := by
  rw [PowerSeries.algebraMap_apply']
  simp

/-- After the numerator has ended, a coefficient is zero if the preceding
denominator-degree window is zero. -/
theorem coeff_forced {F : PowerSeries ℚ} {p q : Polynomial ℚ}
    (hq : q.coeff 0 ≠ 0)
    (h : algebraMap (Polynomial ℚ) (PowerSeries ℚ) q * F = algebraMap _ _ p)
    {n : ℕ} (hn : p.natDegree < n)
    (hprev : ∀ j, j < n → n ≤ j + q.natDegree → PowerSeries.coeff j F = 0) :
    PowerSeries.coeff n F = 0 := by
  have hcoeff := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul, coeff_polynomial, Polynomial.coeff_eq_zero_of_natDegree_lt hn] at hcoeff
  rw [Finset.sum_eq_single (0, n)] at hcoeff
  · rw [coeff_polynomial] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left hq
  · rintro ⟨i,j⟩ hij hne
    have hsum : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change PowerSeries.coeff i _ * PowerSeries.coeff j F = 0
    rw [coeff_polynomial]
    by_cases hi : q.natDegree < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    · have hpos : i ≠ 0 := by
        rintro rfl
        exact hne (by simpa using hsum)
      rw [hprev j (by omega) (by omega), mul_zero]
  · intro hnmem
    exact (hnmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add n))).elim

/-- A run of zero coefficients past the numerator persists forever. -/
theorem zero_from_window {F : PowerSeries ℚ} {p q : Polynomial ℚ}
    (hq : q.coeff 0 ≠ 0)
    (h : algebraMap (Polynomial ℚ) (PowerSeries ℚ) q * F = algebraMap _ _ p)
    {start : ℕ} (hs : p.natDegree < start)
    (hw : ∀ j, start ≤ j → j < start + q.natDegree → PowerSeries.coeff j F = 0) :
    ∀ n, start ≤ n → PowerSeries.coeff n F = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases within : n < start + q.natDegree
    · exact hw n hn within
    · apply coeff_forced hq h (hs.trans_le hn)
      intro j hj hband
      exact ih j hj (by omega)

end ConjugacyRationalSeries

end

/-! ## Flat intervals in sparse monotone sequences -/

section

namespace FlatGaps

/-- If each of the first `k` consecutive blocks contains a change, the last
endpoint exceeds the initial value by at least `k`. -/
theorem growth_on_blocks {a : ℕ → ℕ} (ha : Monotone a) (N L k : ℕ)
    (h : ∀ i < k, ∃ j ≤ L, a (N + i * L + j) ≠ a (N + i * L)) :
    a N + k ≤ a (N + k * L) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have before := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨j, hj, changed⟩ := h k (Nat.lt_succ_self k)
    have step : a (N + k * L) < a (N + k * L + j) :=
      lt_of_le_of_ne (ha (Nat.le_add_right _ _)) changed.symm
    have last := ha (Nat.add_le_add_left hj (N + k * L))
    rw [show N + k.succ * L = N + k * L + L by rw [Nat.succ_mul, Nat.add_assoc]]
    omega

/-- If every sufficiently late block contains a change, its endpoints obey a
linear lower bound. This includes the initial value before the first block. -/
theorem linear_of_no_flat {a : ℕ → ℕ} (ha : Monotone a) (N L : ℕ)
    (h : ∀ m ≥ N, ∃ j ≤ L, a (m + j) ≠ a m) (k : ℕ) :
    a N + k ≤ a (N + k * L) :=
  growth_on_blocks ha N L k fun i _ => h (N + i * L) (Nat.le_add_right _ _)

/-- An explicit small value forces a full flat block between `N` and `n`.
The interval includes both endpoints and contains `L` adjacent increments. -/
theorem flat_before_of_small {a : ℕ → ℕ} (ha : Monotone a) {N L n : ℕ}
    (hn : 2 * (N + L) ≤ n) (hsmall : (2 * L) * a n < n) :
    ∃ m ≥ N, m + L ≤ n ∧ ∀ j ≤ L, a (m + j) = a m := by
  have bound : N + (a n + 1) * L ≤ n := by nlinarith
  have upper := ha bound
  have flat : ∃ i < a n + 1, ∀ j ≤ L, a (N + i * L + j) = a (N + i * L) := by
    by_contra! changes
    have lower := growth_on_blocks ha N L (a n + 1) changes
    omega
  obtain ⟨i, hi, unchanged⟩ := flat
  refine ⟨N + i * L, Nat.le_add_right _ _, ?_, unchanged⟩
  calc
    N + i * L + L = N + (i + 1) * L := by ring
    _ ≤ N + (a n + 1) * L := Nat.add_le_add_left (Nat.mul_le_mul_right L hi) N
    _ ≤ n := bound

/-- Arbitrarily late small ratios force arbitrarily late plateaus of every length. -/
theorem arbitrarily_late_flat {a : ℕ → ℕ} (ha : Monotone a)
    (hsmall : ∀ M T : ℕ, ∃ n ≥ T, M * a n < n) (L N : ℕ) :
    ∃ m ≥ N, ∀ j ≤ L, a (m + j) = a m := by
  obtain ⟨n, hn, hlow⟩ := hsmall (2 * L) (2 * (N + L))
  obtain ⟨m, hm, _, hflat⟩ := flat_before_of_small ha hn hlow
  exact ⟨m, hm, hflat⟩


end FlatGaps

end

/-! ## Flat intervals and the registered rationality predicate -/

section

namespace ConjugacyRationalSeries

open OMA.S_arxiv_2610_37334

/-- For a rational series, one sufficiently long constant interval beyond a fixed
threshold forces all subsequent coefficients to equal that constant. -/
theorem rational_has_flat_window_bound {F : PowerSeries ℚ} (hF : RationalSeries F) :
    ∃ N L : ℕ, 0 < L ∧ ∀ m, N ≤ m →
      (∀ j, j ≤ L → PowerSeries.coeff (m+j) F = PowerSeries.coeff m F) →
      ∀ n, m ≤ n → PowerSeries.coeff n F = PowerSeries.coeff m F := by
  obtain ⟨p₀,q₀,hq₀,h₀⟩ := hF
  obtain ⟨p,q,hq,h⟩ := normalize_denominator hq₀ h₀
  let D : PowerSeries ℚ := (1-PowerSeries.X) * F
  let r : Polynomial ℚ := (1-Polynomial.X) * p
  have mapX : algebraMap (Polynomial ℚ) (PowerSeries ℚ) Polynomial.X = PowerSeries.X := by
    rw [PowerSeries.algebraMap_apply']
    simp
  have reprD : algebraMap (Polynomial ℚ) (PowerSeries ℚ) q * D = algebraMap _ _ r := by
    simp only [r, D, map_mul, map_sub, map_one, mapX]
    rw [mul_left_comm, h]
  have delta (k : ℕ) : PowerSeries.coeff (k+1) D = PowerSeries.coeff (k+1) F - PowerSeries.coeff k F := by
    simp [D, sub_mul]
  refine ⟨r.natDegree+1, q.natDegree+1, by omega, ?_⟩
  intro m hm flat
  have hzero : ∀ n, m+1 ≤ n → PowerSeries.coeff n D = 0 := by
    apply zero_from_window hq reprD (by omega)
    intro j low high
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le low
    rw [show m+1+k = (m+k)+1 by omega, delta, show m+k+1 = m+(k+1) by omega,
      flat (k+1) (by omega), flat k (by omega), sub_self]
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hz := hzero (m+k+1) (by omega)
    rw [delta, sub_eq_zero] at hz
    exact hz.trans (ih (by omega))

/-- Unbounded coefficients exhibiting arbitrarily long late flat runs cannot come
from a rational series. The sequence has no monotonicity assumption here. -/
theorem not_rational_of_arbitrarily_flat {F : PowerSeries ℚ}
    (flat : ∀ N L : ℕ, ∃ m ≥ N, ∀ j ≤ L, PowerSeries.coeff (m+j) F = PowerSeries.coeff m F)
    (nonconstant : ∀ m : ℕ, ∃ n ≥ m, PowerSeries.coeff n F ≠ PowerSeries.coeff m F) :
    ¬ RationalSeries F := by
  intro hf
  obtain ⟨N,L,_,hprop⟩ := rational_has_flat_window_bound hf
  obtain ⟨m,hm,hflat⟩ := flat N L
  obtain ⟨n,hn,hdiff⟩ := nonconstant m
  exact hdiff (hprop m hm hflat n hn)

end ConjugacyRationalSeries

end

/-! ## Counting conjugacy classes in word balls -/

section

namespace ConjugacyCount
open OMA.S_arxiv_2610_37334
open OMA.R_arxiv_2610_37334_R1

universe u
variable {G : Type u} [Group G]

noncomputable def ball (S : Finset G) (n : ℕ) : Finset (ConjClasses G) := by
  classical
  exact (Finset.range (n+1)).biUnion (classesOfWords S)

theorem ball_mono (S : Finset G) : Monotone (ball S) := by
  classical
  intro n m hnm c hc
  obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hc
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (by omega)), h⟩

theorem all_words (S : Finset G) (hs : ∀ x ∈ S, x⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    ∃ l : List G, (∀ y ∈ l, y ∈ S) ∧ l.prod = x := by
  have hx : x ∈ Subgroup.closure (S : Set G) := by rw [hg]; trivial
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨[], by simp, by simp⟩
  | mul_left a ha b _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨a :: l, by simpa using And.intro ha hl, by simp⟩
  | inv_mul_cancel a ha b _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨a⁻¹ :: l, by simpa using And.intro (hs a ha) hl, by simp⟩

theorem reaches (S : Finset G) (hs : ∀ x ∈ S, x⁻¹ ∈ S)
    (hg : Subgroup.closure (S : Set G) = ⊤) (c : ConjClasses G) :
    ∃ n, c ∈ ball S n := by
  classical
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
  obtain ⟨l, hl, rfl⟩ := all_words S hs hg x
  exact ⟨l.length, Finset.mem_biUnion.mpr ⟨l.length, Finset.mem_range.mpr (by omega),
    (mem_classesOfWords S _ _).mpr ⟨l, rfl, hl, rfl⟩⟩⟩

theorem ball_unbounded [Infinite (ConjClasses G)] (S : Finset G)
    (hs : ∀ x ∈ S, x⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤) (k : ℕ) :
    ∃ n, k ≤ (ball S n).card := by
  classical
  obtain ⟨t, _, ht⟩ := (Set.infinite_univ (α := ConjClasses G)).exists_subset_card_eq k
  choose radius present using reaches S hs hg
  refine ⟨t.sup radius, ht ▸ Finset.card_le_card ?_⟩
  intro x hx
  exact ball_mono S (Finset.le_sup hx) (present x)

theorem coeff_ball (S : Finset G) (n : ℕ) :
    PowerSeries.coeff n (conjugacyGrowth S) = ((ball S n).card : ℚ) := by
  classical
  exact PowerSeries.coeff_mk _ _

end ConjugacyCount

end

/-! ## The conjugacy-growth criterion -/

section

namespace ConjugacyCount
open OMA.S_arxiv_2610_37334

universe u
variable {G : Type u} [Group G] [Infinite (ConjClasses G)]

/-- With infinitely many conjugacy classes, arbitrarily small ratios of the
registered cumulative count to the word radius force irrationality. -/
theorem irrational_of_sublinear_subsequence (S : Finset G)
    (hs : ∀ x ∈ S, x⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    (hsmall : ∀ M T : ℕ, ∃ n ≥ T, M * (ball S n).card < n) :
    ¬ RationalSeries (conjugacyGrowth S) := by
  have mono : Monotone (fun n => (ball S n).card) := fun _ _ h => Finset.card_le_card (ball_mono S h)
  apply ConjugacyRationalSeries.not_rational_of_arbitrarily_flat
  · intro N L
    obtain ⟨m, hm, flat⟩ := FlatGaps.arbitrarily_late_flat mono hsmall L N
    refine ⟨m, hm, fun j hj => ?_⟩
    rw [coeff_ball, coeff_ball, flat j hj]
  · intro m
    obtain ⟨n, hn⟩ := ball_unbounded S hs hg ((ball S m).card + 1)
    refine ⟨max n m, le_max_right _ _, ?_⟩
    rw [coeff_ball, coeff_ball]
    have hle := mono (le_max_left n m)
    exact_mod_cast (show (ball S (max n m)).card ≠ (ball S m).card by
      change (ball S n).card ≤ (ball S (max n m)).card at hle
      omega)

/-- A rational registered series with infinitely many classes has an eventual
linear lower bound on its cumulative coefficients. -/
theorem rational_implies_linear_lower_bound (S : Finset G)
    (hs : ∀ x ∈ S, x⁻¹ ∈ S) (hg : Subgroup.closure (S : Set G) = ⊤)
    (hr : RationalSeries (conjugacyGrowth S)) :
    ∃ M T : ℕ, ∀ n ≥ T, n ≤ M * (ball S n).card := by
  by_contra! h
  exact irrational_of_sublinear_subsequence S hs hg h hr

end ConjugacyCount

end

#print axioms ConjugacyCount.irrational_of_sublinear_subsequence
#print axioms ConjugacyCount.rational_implies_linear_lower_bound
