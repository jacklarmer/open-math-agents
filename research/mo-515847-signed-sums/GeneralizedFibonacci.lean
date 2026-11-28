import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum absolute signed sums of a generalized Fibonacci sequence

The seeds are real numbers `0 < A < B`, with the zeroth term equal to `A`. For a prefix of
length `n`, the least absolute signed sum is `0`, `A`, or `B - A` according as `n` is
congruent to `0`, `1`, or `2` modulo three. The final theorem gives the corresponding
formula for every consecutive interval.
-/

namespace SignedFibonacci

def term (A B : ℝ) : ℕ → ℝ
  | 0 => A
  | 1 => B
  | n + 2 => term A B n + term A B (n+1)

def signedSum (A B : ℝ) (σ : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n + 1 => signedSum A B σ n + (if σ n then term A B n else -term A B n)

def residual (A B : ℝ) (n : ℕ) : ℝ :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then A else B-A

theorem signedSum_congr_prefix (A B : ℝ) (σ τ : ℕ → Bool) (n : ℕ)
    (h : ∀ i < n, σ i = τ i) : signedSum A B σ n = signedSum A B τ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [signedSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem residual_add_three (A B : ℝ) (n : ℕ) :
    residual A B (n+3) = residual A B n := by
  simp [residual]

theorem term_order (A B : ℝ) (ha : 0 < A) (hab : A < B) (n : ℕ) :
    0 < term A B n ∧ term A B n < term A B (n + 1) := by
  induction n with
  | zero => exact ⟨ha, hab⟩
  | succ n ih =>
    change 0 < term A B (n + 1) ∧ term A B (n + 1) < term A B n + term A B (n + 1)
    exact ⟨ih.1.trans ih.2, lt_add_of_pos_left _ ih.1⟩

private theorem prefix_upper (A B : ℝ) (ha : 0 < A) (hab : A < B) (σ : ℕ → Bool) (n : ℕ) :
    |signedSum A B σ n| + B ≤ term A B (n + 1) := by
  induction n with
  | zero => simp [signedSum, term]
  | succ n ih =>
    have ht := (term_order A B ha hab n).1.le
    have hs : |(if σ n then term A B n else -term A B n)| = term A B n := by
      split <;> simp [abs_of_nonneg ht]
    have h := abs_add_le (signedSum A B σ n) (if σ n then term A B n else -term A B n)
    rw [hs] at h
    change |signedSum A B σ n + (if σ n then term A B n else -term A B n)| + B ≤
      term A B n + term A B (n + 1)
    linarith

theorem prefix_gap (A B : ℝ) (ha : 0 < A) (hab : A < B) (σ : ℕ → Bool) (n : ℕ)
    (hn : 0 < n) : |signedSum A B σ n| + B ≤ 2 * term A B n := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k =>
    have inc := (term_order A B ha hab k).2
    have hu := prefix_upper A B ha hab σ (k + 1)
    change |signedSum A B σ (k + 1)| + B ≤ term A B k + term A B (k + 1) at hu
    linarith

/-- Any signed prefix can be extended by three terms without changing its sum. -/
private theorem extend_by_three (A B : ℝ) (σ : ℕ → Bool) (n : ℕ) :
    ∃ τ : ℕ → Bool, signedSum A B τ (n+3) = signedSum A B σ n := by
  let τ (i : ℕ) : Bool := if i < n then σ i else decide (i < n + 2)
  refine ⟨τ, ?_⟩
  have hprefix : signedSum A B τ n = signedSum A B σ n :=
    signedSum_congr_prefix A B τ σ n (fun i hi => by simp [τ, hi])
  have h₀ : τ n = true := by simp [τ]
  have h₁ : τ (n+1) = true := by simp [τ]
  have h₂ : τ (n+2) = false := by simp [τ]
  simp [signedSum, h₀, h₁, h₂, hprefix, term]

theorem residual_attained (A B : ℝ) (ha : 0 < A) (hab : A < B) (n : ℕ) :
    ∃ σ : ℕ → Bool, |signedSum A B σ n| = residual A B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨fun _ => true, by simp [signedSum, residual]⟩
    | 1 => exact ⟨fun _ => true, by simp [signedSum, term, residual, abs_of_pos ha]⟩
    | 2 =>
      refine ⟨fun i => decide (i = 1), ?_⟩
      have hp : 0 < -A + B := by linarith
      simp [signedSum, term, residual, abs_of_pos hp]
      ring
    | n + 3 =>
      obtain ⟨σ, hσ⟩ := ih n (by omega)
      obtain ⟨τ, hτ⟩ := extend_by_three A B σ n
      exact ⟨τ, by rw [hτ, residual_add_three, hσ]⟩

private theorem residual_le_second (A B : ℝ) (ha : 0 < A) (hab : A < B) (n : ℕ) :
    residual A B n ≤ B := by
  unfold residual
  split
  · linarith
  · split <;> linarith

/-- A signed triple of consecutive Fibonacci terms either cancels or has magnitude at least
twice its first term. In the latter case the prefix gap controls the entire new sum. -/
private theorem triple_lower (x a b B d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hgap : |x| + B ≤ 2 * a) (hd : d ≤ B) (hprefix : d ≤ |x|) (u v w : Bool) :
    d ≤ |x + (if u then a else -a) + (if v then b else -b) +
      (if w then a + b else -(a + b))| := by
  have hpos := le_abs_self x
  have hneg := neg_le_abs x
  cases u <;> cases v <;> cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first
    | (convert hprefix using 1; congr 1; linarith)
    | (apply le_trans ?_ (le_abs_self _); linarith)
    | (apply le_trans ?_ (neg_le_abs _); linarith)

theorem lower_bound (A B : ℝ) (ha : 0 < A) (hab : A < B) (σ : ℕ → Bool) (n : ℕ) :
    residual A B n ≤ |signedSum A B σ n| := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [residual, signedSum]
    | 1 => cases h : σ 0 <;> simp [residual, signedSum, term, h, abs_of_pos ha]
    | 2 =>
      change B - A ≤ |signedSum A B σ 2|
      cases hu : σ 0 <;> cases hv : σ 1 <;>
        simp only [signedSum, term, hu, hv, Bool.false_eq_true, ↓reduceIte, zero_add] <;>
        first
        | (apply le_trans ?_ (le_abs_self _); linarith)
        | (apply le_trans ?_ (neg_le_abs _); linarith)
    | n + 3 =>
      rw [residual_add_three]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [residual]
      obtain ⟨hnpos, hnlt⟩ := term_order A B ha hab n
      exact triple_lower _ _ _ _ _ hnpos.le hnlt.le (prefix_gap A B ha hab σ n hn)
        (residual_le_second A B ha hab n) (ih n (by omega)) (σ n) (σ (n + 1)) (σ (n + 2))

/-- The least achievable absolute signed sum has period three in the prefix length. -/
theorem minimum_signed_sum (A B : ℝ) (ha : 0 < A) (hab : A < B) (n : ℕ) :
    IsLeast (Set.range (fun σ : ℕ → Bool => |signedSum A B σ n|)) (residual A B n) := by
  refine ⟨residual_attained A B ha hab n, ?_⟩
  rintro y ⟨σ, rfl⟩
  exact lower_bound A B ha hab σ n

/-- Moving the starting index replaces the two seeds by consecutive terms. -/
theorem term_shift (A B : ℝ) (m n : ℕ) :
    term (term A B m) (term A B (m + 1)) n = term A B (m + n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      change term _ _ k + term _ _ (k + 1) = term A B (m + k) + term A B (m + (k + 1))
      rw [ih k (by omega), ih (k + 1) (by omega)]

private theorem signedSum_shift (A B : ℝ) (σ : ℕ → Bool) (m n : ℕ) :
    signedSum A B σ (m + n) - signedSum A B σ m =
      signedSum (term A B m) (term A B (m + 1)) (fun i => σ (m + i)) n := by
  induction n with
  | zero => simp [signedSum]
  | succ k ih =>
    simp only [Nat.add_succ, signedSum, term_shift]
    rw [← ih]
    let z := if σ (m + k) then term A B (m + k) else -term A B (m + k)
    change (signedSum A B σ (m + k) + z) - signedSum A B σ m =
      (signedSum A B σ (m + k) - signedSum A B σ m) + z
    ring

/-- On the interval of indices from `m` through `m+n-1`, the extremal value follows
the same three cases, with the two seeds taken at indices `m` and `m+1`. -/
theorem minimum_interval (A B : ℝ) (ha : 0 < A) (hab : A < B) (m n : ℕ) :
    IsLeast (Set.range (fun σ : ℕ → Bool => |signedSum A B σ (m + n) - signedSum A B σ m|))
      (residual (term A B m) (term A B (m + 1)) n) := by
  obtain ⟨hpos, hlt⟩ := term_order A B ha hab m
  constructor
  · obtain ⟨τ, hτ⟩ := residual_attained _ _ hpos hlt n
    let σ : ℕ → Bool := fun j => τ (j - m)
    refine ⟨σ, ?_⟩
    change |signedSum A B σ (m + n) - signedSum A B σ m| = _
    rw [signedSum_shift]
    simpa [σ] using hτ
  · rintro y ⟨σ, rfl⟩
    change _ ≤ |signedSum A B σ (m + n) - signedSum A B σ m|
    rw [signedSum_shift]
    exact lower_bound _ _ hpos hlt _ n

#print axioms minimum_signed_sum
#print axioms minimum_interval

end SignedFibonacci
