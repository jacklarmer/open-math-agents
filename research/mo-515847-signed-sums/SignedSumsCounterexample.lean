import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A counterexample to the revised conjecture of MathOverflow 515847.
The positive integers begin 3, 5, 6, 7, 13, 19, 20, 39. Their signed-sum minimum is
two at every completed block. The ratio limsup is one half and all lattice-distance series diverge.
Source: https://mathoverflow.net/questions/515847/when-can-a-sequence-of-positive-integers-be-signed-to-give-eventually-at-most-1 -/

namespace MO515847

/-- The first term of each new block. The corresponding odd integer is 2x+1. -/
def scale : ℕ → ℕ
  | 0 => 6
  | j+1 => 3 * scale j + 1

def a : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | n+2 => if n % 3 = 0 then scale (n/3) else if n % 3 = 1 then scale (n/3)+1
            else 2 * scale (n/3) + 1

@[simp] theorem block_first (j : ℕ) : a (3*j+2) = scale j := by
  simp [a]

@[simp] theorem block_second (j : ℕ) : a (3*j+3) = scale j + 1 := by
  change (if (3*j+1)%3=0 then _ else if (3*j+1)%3=1 then _ else _) = _
  have h₁ : (3*j+1)%3 = 1 := by omega
  have h₂ : (3*j+1)/3 = j := by omega
  simp [h₁, h₂]

@[simp] theorem block_third (j : ℕ) : a (3*j+4) = 2*scale j + 1 := by
  change (if (3*j+2)%3=0 then _ else if (3*j+2)%3=1 then _ else _) = _
  have h₁ : (3*j+2)%3 = 2 := by omega
  have h₂ : (3*j+2)/3 = j := by omega
  simp [h₁, h₂]

theorem scale_ge (j : ℕ) : 6 ≤ scale j := by
  induction j with
  | zero => decide
  | succ j ih => simp only [scale]; omega

theorem a_pos (n : ℕ) : 0 < a n := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    have h := scale_ge (n/3)
    simp only [a]
    split <;> first | omega | split <;> omega

def pref (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, a i

@[simp] theorem pref_succ (n : ℕ) : pref (n+1) = pref n + a n :=
  Finset.sum_range_succ _ _

theorem pref_block (j : ℕ) : pref (3*j+2) + 4 = 2*scale j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 3*(j+1)+2 = (3*j+2)+3 by omega]
    rw [pref_succ (3*j+4), pref_succ (3*j+3), pref_succ (3*j+2),
      block_first, block_second, block_third]
    simp only [scale]
    omega

def contribution (σ : ℕ → Bool) (i : ℕ) : ℤ :=
  if σ i then (a i : ℤ) else -(a i : ℤ)

def value (σ : ℕ → Bool) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, contribution σ i

@[simp] theorem value_succ (σ : ℕ → Bool) (n : ℕ) :
    value σ (n+1) = value σ n + contribution σ n :=
  Finset.sum_range_succ _ _

end MO515847

namespace MO515847

private theorem abs_value_le (σ : ℕ → Bool) (n : ℕ) : |value σ n| ≤ (pref n : ℤ) := by
  induction n with
  | zero => simp [value, pref]
  | succ n ih =>
    rw [value_succ, pref_succ, Nat.cast_add]
    apply (abs_add_le ..).trans
    apply add_le_add ih
    cases h : σ n <;> simp [contribution, h]

private def increment (σ : ℕ → Bool) (j : ℕ) : ℤ :=
  contribution σ (3*j+2) + contribution σ (3*j+3) + contribution σ (3*j+4)

private theorem split_block (σ : ℕ → Bool) (j : ℕ) :
    value σ (3*(j+1)+2) = value σ (3*j+2) + increment σ j := by
  rw [show 3*(j+1)+2 = 3*j+4+1 by omega,
    value_succ σ (3*j+4), value_succ σ (3*j+3), value_succ σ (3*j+2)]
  unfold increment
  ring

private theorem increment_gap (σ : ℕ → Bool) (j : ℕ) :
    increment σ j = 0 ∨ 2*(scale j : ℤ) ≤ |increment σ j| := by
  have hp : (0 : ℤ) ≤ scale j := by positivity
  unfold increment contribution
  cases σ (3*j+2) <;> cases σ (3*j+3) <;> cases σ (3*j+4) <;>
    simp only [block_first, block_second, block_third, Bool.false_eq_true,
      if_false, if_true, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    <;> first
      | (left; omega)
      | (right; exact (by
          first | (apply le_trans _ (le_abs_self _); omega)
                | (apply le_trans _ (neg_le_abs _); omega)))

theorem completed_lower (σ : ℕ → Bool) (j : ℕ) : 2 ≤ |value σ (3*j+2)| := by
  induction j with
  | zero =>
    have h : value σ 2 = contribution σ 0 + contribution σ 1 := by
      simp [value, Finset.sum_range_succ]
    change 2 ≤ |value σ 2|
    rw [h]
    cases h₀ : σ 0 <;> cases h₁ : σ 1 <;> norm_num [contribution, h₀, h₁, a]
  | succ j ih =>
    rw [split_block]
    rcases increment_gap σ j with hz | hg
    · simpa only [hz, add_zero] using ih
    · have total : (pref (3*j+2) : ℤ) + 4 = 2*(scale j : ℤ) := by
        exact_mod_cast pref_block j
      have hp := abs_value_le σ (3*j+2)
      have eqn : (value σ (3*j+2) + increment σ j) + -value σ (3*j+2) =
          increment σ j := by ring
      have tri := abs_add_le (value σ (3*j+2) + increment σ j) (-value σ (3*j+2))
      rw [eqn, abs_neg] at tri
      omega

theorem not_eventually_small :
    ¬ ∃ N : ℕ, ∀ n ≥ N, ∃ σ : ℕ → Bool, |value σ n| ≤ 1 := by
  rintro ⟨N, h⟩
  obtain ⟨σ, hs⟩ := h (3*N+2) (by omega)
  have hl := completed_lower σ N
  omega


end MO515847

namespace MO515847

/-- Start with minus, plus, then use plus, plus, minus on each triple. -/
private def blockSign (i : ℕ) : Bool :=
  decide (i = 1 ∨ (0 < i ∧ i % 3 ≠ 1))

theorem two_attained : ∃ σ : ℕ → Bool, ∀ j : ℕ, value σ (3*j+2) = 2 := by
  refine ⟨blockSign, ?_⟩
  intro j
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have h₀ : blockSign (3*j+2) = true := by simp [blockSign]
    have h₁ : blockSign (3*j+3) = true := by simp [blockSign]
    have h₂ : blockSign (3*j+4) = false := by simp [blockSign]
    rw [show 3*(j+1)+2 = (((3*j+2)+1)+1)+1 by omega,
      value_succ, value_succ, value_succ, ih]
    change 2 + contribution blockSign (3*j+2) + contribution blockSign (3*j+3) +
      contribution blockSign (3*j+4) = 2
    simp [contribution, h₀, h₁, h₂]
    omega


end MO515847

namespace MO515847

/-- The distance to the nearest point of the lattice of spacing `l`. -/
noncomputable def latticeDist (l x : ℝ) : ℝ :=
  |x - l * (round (x/l) : ℤ)|

theorem latticeDist_isLeast (l x : ℝ) (hl : 0 < l) :
    IsLeast (Set.range (fun k : ℤ => |x - l * k|)) (latticeDist l x) := by
  refine ⟨⟨round (x/l), rfl⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h (z : ℤ) : |x - l * z| = l * |x/l - z| := by
    calc
      _ = |l * (x/l - z)| := by
        rw [mul_sub, mul_div_cancel₀ _ hl.ne']
      _ = _ := by rw [abs_mul, abs_of_pos hl]
  change |x - l * (round (x/l) : ℤ)| ≤ |x - l * k|
  rw [h, h]
  exact mul_le_mul_of_nonneg_left (round_le _ _) hl.le

theorem consecutive_lattice_bound (l x : ℝ) (hl : 1 < l) :
    min 1 (l-1) ≤ latticeDist l x + latticeDist l (x+1) := by
  let k := round (x / l)
  let q := round ((x+1) / l)
  change min 1 (l-1) ≤ |x - l*(k:ℝ)| + |x+1-l*(q:ℝ)|
  by_cases hq : q ≤ k
  · have hprod : l * (q:ℝ) ≤ l * (k:ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by linarith)
    apply (min_le_left _ _).trans
    linarith [neg_le_abs (x-l*k), le_abs_self (x+1-l*q)]
  · have hk : k+1 ≤ q := by omega
    have hk' : (k:ℝ)+1 ≤ (q:ℝ) := by exact_mod_cast hk
    have hprod := mul_le_mul_of_nonneg_left hk' (by linarith : 0 ≤ l)
    rw [mul_add, mul_one] at hprod
    apply (min_le_right _ _).trans
    linarith [le_abs_self (x-l*k), neg_le_abs (x+1-l*q)]

/-- A consecutive pair at a fixed place in each three-term block forces
the partial sums of lattice distances to tend to positive infinity. -/
theorem diverges_of_consecutive_blocks (x : ℕ → ℝ)
    (hp : ∀ j, x (3*j+3) = x (3*j+2) + 1) (l : ℝ) (hl : 1 < l) :
    Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, latticeDist l (x i))
      Filter.atTop Filter.atTop := by
  let c : ℝ := min 1 (l-1)
  have hc : 0 < c := lt_min (by norm_num) (by linarith)
  let d (i : ℕ) := latticeDist l (x i)
  have hd (i) : 0 ≤ d i := abs_nonneg _
  have hpair (j : ℕ) : c ≤ d (3*j+2) + d (3*j+3) := by
    change c ≤ latticeDist l (x _) + latticeDist l (x _)
    rw [hp j]
    exact consecutive_lattice_bound _ _ hl
  let prefixSum (n : ℕ) := ∑ i ∈ Finset.range n, d i
  have hlow (j : ℕ) : (j:ℝ)*c ≤ prefixSum (3*j+2) := by
    induction j with
    | zero => simpa [prefixSum] using (Finset.sum_nonneg (s := Finset.range 2) (f := d) (fun i _ => hd i))
    | succ j ih =>
      have hnext (i : ℕ) : prefixSum (i+1) = prefixSum i + d i := Finset.sum_range_succ d i
      rw [show 3*(j+1)+2 = (3*j+2)+1+1+1 by omega, hnext, hnext, hnext,
        Nat.cast_succ, add_mul, one_mul]
      linarith [hpair j, hd (3*j+4)]
  apply Filter.tendsto_atTop_atTop_of_monotone (f := prefixSum)
  · intro n m hnm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) (fun i _ _ => hd i)
  · intro r
    obtain ⟨j, hj⟩ := exists_nat_gt (r/c)
    exact ⟨3*j+2, ((div_lt_iff₀ hc).mp hj).le.trans (hlow j)⟩

theorem lattice_condition (l : ℝ) (hl : 1 < l) :
    Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, latticeDist l (a i))
      Filter.atTop Filter.atTop := by
  apply diverges_of_consecutive_blocks (fun i => (a i : ℝ)) _ l hl
  intro j
  simp


end MO515847

namespace MO515847

open Filter

noncomputable def ratio (n : ℕ) : ℝ := (a n : ℝ) / (pref n : ℝ)

private lemma block_ratio_arith (j : ℕ) :
    (∀ k < 3, 4 * a (3*j+2+k) ≤ 3 * pref (3*j+2+k)) ∧
    (∀ k < 3, 2 * a (3*j+2+k) ≤ pref (3*j+2+k) + 5) ∧
    (∀ k < 3, scale j ≤ pref (3*j+2+k)) := by
  have h := pref_block j
  have hs := scale_ge j
  have h₁ : pref (3*j+3) = pref (3*j+2) + scale j := by
    rw [show 3*j+3 = (3*j+2)+1 by omega, pref_succ, block_first]
  have h₂ : pref (3*j+4) = pref (3*j+3) + (scale j+1) := by
    rw [show 3*j+4 = (3*j+3)+1 by omega, pref_succ, block_second]
  have h₃ := block_third j
  have h₄ := block_second j
  have h₅ := block_first j
  refine ⟨?_, ?_, ?_⟩ <;> intro k hk <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] <;> omega

private lemma ratio_control (n : ℕ) (hn : 2 ≤ n) :
    4 * a n ≤ 3 * pref n ∧ 2 * a n ≤ pref n + 5 ∧
      scale ((n-2)/3) ≤ pref n := by
  let j := (n-2)/3
  let k := (n-2)%3
  have hk : k < 3 := Nat.mod_lt _ (by decide)
  have hn' : 3*j+2+k = n := by dsimp [j,k]; omega
  obtain ⟨h₁,h₂,h₃⟩ := block_ratio_arith j
  have h₄ : scale j ≤ pref n := by simpa only [hn'] using h₃ k hk
  exact ⟨hn' ▸ h₁ k hk, hn' ▸ h₂ k hk, h₄⟩

theorem ratio_le_three_quarters (n : ℕ) (hn : 2 ≤ n) : ratio n ≤ 3/4 := by
  obtain ⟨h, _, hp⟩ := ratio_control n hn
  have hp' : 0 < (pref n : ℝ) := by
    exact_mod_cast (show 0 < pref n by have := scale_ge ((n-2)/3); omega)
  apply (div_le_iff₀ hp').2
  have h' : 4 * (a n : ℝ) ≤ 3 * (pref n : ℝ) := by exact_mod_cast h
  linarith

theorem ratio_limsup_lt_one : limsup ratio atTop < 1 := by
  have h : limsup ratio atTop ≤ 3/4 := by
    apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop
      (show ∀ n, 0 ≤ ratio n from fun n => by unfold ratio; positivity))
    exact eventually_atTop.mpr ⟨2, fun n hn => ratio_le_three_quarters n hn⟩
  linarith

theorem ratio_limsup_eq_half : limsup ratio atTop = 1/2 := by
  have hlow : ∀ n, 0 ≤ ratio n := fun n => by unfold ratio; positivity
  have hupper : ∀ᶠ n in atTop, ratio n ≤ 3/4 :=
    eventually_atTop.mpr ⟨2, fun n hn => ratio_le_three_quarters n hn⟩
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (5 / (2 * ε))
    apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop hlow)
    refine eventually_atTop.mpr ⟨max 2 N, ?_⟩
    intro n hn
    have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
    have hNn : N ≤ n := (le_max_right _ _).trans hn
    have hlen (k : ℕ) : k ≤ pref k := by
      induction k with
      | zero => omega
      | succ k ih => rw [pref_succ]; have := a_pos k; omega
    have hn₃ : (N : ℝ) ≤ (pref n : ℝ) := by exact_mod_cast hNn.trans (hlen n)
    have hn₄ : 0 < (pref n : ℝ) := by
      exact_mod_cast (show 0 < pref n by have := hlen n; omega)
    apply (div_le_iff₀ hn₄).2
    have hsmall : 2 * (a n : ℝ) ≤ (pref n : ℝ) + 5 := by
      exact_mod_cast (ratio_control n hn₂).2.1
    have hlarge := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp (hN.trans_le hn₃)
    linarith
  · apply le_limsup_of_le ⟨3/4, hupper⟩
    intro b hb
    obtain ⟨N, hN⟩ := eventually_atTop.mp hb
    specialize hN (3*N+2) (by omega)
    refine le_trans ?_ hN
    have h := pref_block N
    have hpos : 0 < (pref (3*N+2) : ℝ) := by
      exact_mod_cast (show 0 < pref (3*N+2) by have := scale_ge N; omega)
    apply (le_div_iff₀ hpos).2
    rw [block_first]
    have h' : (pref (3*N+2) : ℝ) + 4 = 2*(scale N : ℝ) := by exact_mod_cast h
    linarith


end MO515847

namespace MO515847

theorem odd_scale (j : ℕ) : 2 * scale j + 1 = 13 * 3^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [scale, pow_succ]; omega

/-- The exact minimum at each prefix length with a whole number of blocks. -/
theorem completed_minimum (j : ℕ) :
    IsLeast (Set.range (fun σ : ℕ → Bool => |value σ (3*j+2)|)) 2 := by
  obtain ⟨σ, hσ⟩ := two_attained
  constructor
  · refine ⟨σ, ?_⟩
    change |value σ (3*j+2)| = 2
    rw [hσ j]
    decide
  · rintro _ ⟨τ, rfl⟩
    exact completed_lower τ j

/-- The revised conjecture uses prefix lengths and indexes the first term by zero.
    The lattice distance is the attained minimum proved in latticeDist_isLeast. -/
def RevisedConjecture : Prop :=
  ∀ x : ℕ → ℕ, (∀ n, 0 < x n) →
    (∀ l : ℝ, 1 < l → Filter.Tendsto
      (fun n => ∑ i ∈ Finset.range n, latticeDist l (x i)) Filter.atTop Filter.atTop) →
    Filter.limsup (fun n => (x n : ℝ) / ((∑ i ∈ Finset.range n, x i : ℕ) : ℝ)) Filter.atTop < 1 →
    ∃ N : ℕ, ∀ n ≥ N, ∃ σ : ℕ → Bool,
      |∑ i ∈ Finset.range n, (if σ i then (x i : ℤ) else -(x i : ℤ))| ≤ 1

theorem revised_conjecture_false : ¬ RevisedConjecture := by
  intro h
  exact not_eventually_small (h a a_pos lattice_condition ratio_limsup_lt_one)

theorem counterexample :
    (∀ n, 0 < a n) ∧
    (∀ l : ℝ, 1 < l → Filter.Tendsto
      (fun n => ∑ i ∈ Finset.range n, latticeDist l (a i)) Filter.atTop Filter.atTop) ∧
    Filter.limsup ratio Filter.atTop = 1 / 2 ∧
    (∀ j, IsLeast (Set.range (fun σ : ℕ → Bool => |value σ (3*j+2)|)) 2) ∧
    ¬ RevisedConjecture :=
  ⟨a_pos, lattice_condition, ratio_limsup_eq_half, completed_minimum, revised_conjecture_false⟩

#print axioms latticeDist_isLeast
#print axioms lattice_condition
#print axioms ratio_limsup_eq_half
#print axioms completed_minimum
#print axioms revised_conjecture_false
#print axioms counterexample

end MO515847
