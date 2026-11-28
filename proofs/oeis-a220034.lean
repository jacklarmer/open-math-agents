import OMAStatements.S_oeis_a220034
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Bool.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Card

/-!
# Four-row binary arrays in OEIS A220034

R. H. Hardin defined the image of lexicographically sorted binary arrays under the
horizontal and main-diagonal minimum rule. Colin Barker conjectured its generating
function and recurrence in 2018. See https://oeis.org/A220034.

`HardinRaw.A220034` proves both conjectures for that image, and `HardinRaw.raw_cubic`
gives its exact cubic for widths six and above. The raw image includes only in-bounds
neighbors. The generating function begins at width one.

The proof first checks a 31-state deterministic automaton (with one additional empty
state) against the possible pairs of column heights. Its fourth finite difference
vanishes from the certified starting vector onward. It then proves, under the usual
list lexicographic orders, the bijection from raw binary outputs to realized height
words. The finite tables are checked by the Lean kernel.

Checked with Lean 4.33.1 and Mathlib v4.33.1.
-/

namespace HardinFour

abbrev Letter := Fin 5
abbrev State := Fin 32
abbrev Config := Letter → Letter → Bool

def fiveSum (f : Letter → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4

def anyLetter (f : Letter → Bool) : Bool := f 0 || f 1 || f 2 || f 3 || f 4

def cap (l : Letter) : ℕ := if l.val = 4 then 4 else l.val - 1

def initial (l _c : Letter) : Bool := l.val == 4

/-- Extend a possible pair of consecutive input heights by the next output letter. -/
def advance (P : Config) (b : Letter) : Config := fun c t =>
  decide (t ≤ c) && anyLetter (fun l => P l c && (min t.val (cap l) == b.val))

/-- The right boundary has sentinel height four. -/
def terminal (P : Config) (b : Letter) : Bool :=
  anyLetter (fun l => anyLetter (fun c => P l c && (min c.val (cap l) == b.val)))

/-- Indexed by the number of letters preceding the final one. -/
def modelCount : ℕ → Config → ℕ
  | 0, P => fiveSum (fun b => if terminal P b then 1 else 0)
  | n+1, P => fiveSum (fun b => modelCount n (advance P b))

/-- The ordinary generating function starts at length one. -/
def outputCount : ℕ → ℕ
  | 0 => 0
  | n+1 => modelCount n initial

private def masks : Array ℕ := #[32505856, 1082401, 2164800, 4329472, 8650752, 16777216, 1, 96, 64, 1024, 6144, 4096, 32768, 65536, 393216, 262144, 1048576, 2097152, 4194304, 8388608, 97, 1056, 6208, 32, 33792, 67584, 397312, 2048, 131072, 1120, 71680, 0]

def represents (q : State) : Config := fun l c =>
  masks[q.val]!.testBit (5 * l.val + c.val)

private def edges : Array (Array State) :=
  #[
    #[1, 2, 3, 4, 5],
    #[6, 31, 31, 31, 31],
    #[7, 8, 31, 31, 31],
    #[9, 10, 11, 31, 31],
    #[12, 13, 14, 15, 31],
    #[16, 17, 18, 19, 5],
    #[6, 31, 31, 31, 31],
    #[20, 31, 31, 31, 31],
    #[7, 31, 31, 31, 31],
    #[6, 31, 31, 31, 31],
    #[21, 22, 31, 31, 31],
    #[9, 10, 31, 31, 31],
    #[6, 31, 31, 31, 31],
    #[23, 8, 31, 31, 31],
    #[24, 25, 26, 31, 31],
    #[12, 13, 14, 31, 31],
    #[6, 31, 31, 31, 31],
    #[23, 8, 31, 31, 31],
    #[9, 27, 11, 31, 31],
    #[12, 13, 28, 15, 31],
    #[20, 31, 31, 31, 31],
    #[6, 31, 31, 31, 31],
    #[29, 22, 31, 31, 31],
    #[6, 31, 31, 31, 31],
    #[6, 31, 31, 31, 31],
    #[23, 8, 31, 31, 31],
    #[24, 30, 26, 31, 31],
    #[23, 8, 31, 31, 31],
    #[9, 27, 11, 31, 31],
    #[20, 31, 31, 31, 31],
    #[21, 22, 31, 31, 31],
    #[31, 31, 31, 31, 31]]

def dest (q : State) (b : Letter) : State := (edges[q.val]!)[b.val]!

theorem initial_correct : represents 0 = initial := by
  funext l c
  revert l c
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem dest_correct : ∀ q b, represents (dest q b) = advance (represents q) b := by
  have cert : ∀ (q : State) (b c t : Letter),
      represents (dest q b) c t = advance (represents q) b c t := by decide +kernel
  exact fun q b => funext fun c => funext fun t => cert q b c t

private def certRows : Array (Array ℕ) :=
  #[
    #[5, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 0],
    #[8, 1, 2, 3, 4, 5, 1, 1, 1, 1, 3, 2, 1, 2, 4, 3, 1, 2, 3, 4, 1, 1, 3, 1, 1, 2, 4, 2, 3, 1, 3, 0],
    #[15, 1, 2, 6, 10, 15, 1, 1, 1, 1, 4, 4, 1, 2, 7, 7, 1, 2, 5, 9, 1, 1, 4, 1, 1, 2, 8, 2, 5, 1, 4, 0],
    #[34, 1, 2, 9, 17, 32, 1, 1, 1, 1, 5, 5, 1, 2, 11, 10, 1, 2, 7, 15, 1, 1, 5, 1, 1, 2, 13, 2, 7, 1, 5, 0],
    #[61, 1, 2, 11, 24, 57, 1, 1, 1, 1, 6, 6, 1, 2, 16, 14, 1, 2, 8, 20, 1, 1, 6, 1, 1, 2, 19, 2, 8, 1, 6, 0],
    #[95, 1, 2, 13, 33, 88, 1, 1, 1, 1, 7, 7, 1, 2, 22, 19, 1, 2, 9, 25, 1, 1, 7, 1, 1, 2, 26, 2, 9, 1, 7, 0],
    #[137, 1, 2, 15, 44, 125, 1, 1, 1, 1, 8, 8, 1, 2, 29, 25, 1, 2, 10, 31, 1, 1, 8, 1, 1, 2, 34, 2, 10, 1, 8, 0],
    #[187, 1, 2, 17, 57, 169, 1, 1, 1, 1, 9, 9, 1, 2, 37, 32, 1, 2, 11, 38, 1, 1, 9, 1, 1, 2, 43, 2, 11, 1, 9, 0],
    #[246, 1, 2, 19, 72, 221, 1, 1, 1, 1, 10, 10, 1, 2, 46, 40, 1, 2, 12, 46, 1, 1, 10, 1, 1, 2, 53, 2, 12, 1, 10, 0],
    #[315, 1, 2, 21, 89, 282, 1, 1, 1, 1, 11, 11, 1, 2, 56, 49, 1, 2, 13, 55, 1, 1, 11, 1, 1, 2, 64, 2, 13, 1, 11, 0]]

private def row (i : ℕ) (q : State) : ℕ := (certRows[i]!)[q.val]!

private def transfer (v : State → ℕ) (q : State) : ℕ := fiveSum (fun b => v (dest q b))

def dp : ℕ → State → ℕ
  | 0, q => row 0 q
  | n+1, q => transfer (dp n) q

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem final_correct : ∀ q : State,
    row 0 q = fiveSum (fun b => if terminal (represents q) b then 1 else 0) := by decide +kernel

theorem model_eq_dp (n : ℕ) (q : State) : modelCount n (represents q) = dp n q := by
  induction n generalizing q with
  | zero => exact (final_correct q).symm
  | succ n ih =>
    simp only [modelCount, dp, transfer, ← dest_correct, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem rows_correct : ∀ (i : Fin 9) (q : State),
    transfer (row i.val) q = row (i.val+1) q := by decide +kernel

private theorem small (n : ℕ) (hn : n < 10) : dp n = row n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext q
    change transfer (dp n) q = row (n+1) q
    rw [ih (by omega)]
    exact rows_correct ⟨n, by omega⟩ q

private theorem transfer_rel (a b c d e : State → ℕ)
    (h : ∀ q, e q + 6 * c q + a q = 4 * d q + 4 * b q) (q : State) :
    transfer e q + 6 * transfer c q + transfer a q =
      4 * transfer d q + 4 * transfer b q := by
  have h0 := h (dest q 0)
  have h1 := h (dest q 1)
  have h2 := h (dest q 2)
  have h3 := h (dest q 3)
  have h4 := h (dest q 4)
  simp only [transfer, fiveSum]
  omega

set_option maxRecDepth 50000 in
private theorem base_fourth_difference : ∀ q : State,
    row 9 q + 6 * row 7 q + row 5 q = 4 * row 8 q + 4 * row 6 q := by decide +kernel

theorem fourth_difference (n : ℕ) (q : State) :
    dp (n+9) q + 6 * dp (n+7) q + dp (n+5) q = 4 * dp (n+8) q + 4 * dp (n+6) q := by
  induction n generalizing q with
  | zero =>
    simpa only [Nat.zero_add, small 9 (by decide), small 7 (by decide),
      small 5 (by decide), small 8 (by decide), small 6 (by decide)] using base_fourth_difference q
  | succ n ih =>
    exact transfer_rel _ _ _ _ _ ih q

theorem recurrence (n : ℕ) :
    outputCount (n+10) + 6 * outputCount (n+8) + outputCount (n+6) =
      4 * outputCount (n+9) + 4 * outputCount (n+7) := by
  simp only [outputCount, ← initial_correct, model_eq_dp]
  exact fourth_difference n 0

def firstValues : Array ℕ := #[0,5,8,15,34,61,95,137,187,246]

theorem prefix_correct (n : ℕ) (hn : n < 10) : outputCount n = firstValues[n]! := by
  cases n with
  | zero => rfl
  | succ m =>
    change modelCount m initial = _
    rw [← initial_correct, model_eq_dp, small m (by omega)]
    have checked : ∀ j : Fin 9, row j.val 0 = firstValues[j.val + 1]! := by decide +kernel
    exact checked ⟨m, by omega⟩

theorem initial_values : (List.range 10).map outputCount = [0,5,8,15,34,61,95,137,187,246] := by
  have reduced (n : Fin 9) : outputCount (n.val+1) = row n.val 0 := by
    rw [outputCount, ← initial_correct, model_eq_dp, small n.val (by omega)]
  change [outputCount 0, outputCount 1, outputCount 2, outputCount 3, outputCount 4, outputCount 5,
    outputCount 6, outputCount 7, outputCount 8, outputCount 9] = _
  have h1 : outputCount 1 = 5 := (reduced ⟨0, by decide⟩).trans (by decide)
  have h2 : outputCount 2 = 8 := (reduced ⟨1, by decide⟩).trans (by decide)
  have h3 : outputCount 3 = 15 := (reduced ⟨2, by decide⟩).trans (by decide)
  have h4 : outputCount 4 = 34 := (reduced ⟨3, by decide⟩).trans (by decide)
  have h5 : outputCount 5 = 61 := (reduced ⟨4, by decide⟩).trans (by decide)
  have h6 : outputCount 6 = 95 := (reduced ⟨5, by decide⟩).trans (by decide)
  have h7 : outputCount 7 = 137 := (reduced ⟨6, by decide⟩).trans (by decide)
  have h8 : outputCount 8 = 187 := (reduced ⟨7, by decide⟩).trans (by decide)
  have h9 : outputCount 9 = 246 := (reduced ⟨8, by decide⟩).trans (by decide)
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rfl

end HardinFour

namespace HardinWords

abbrev Letter := Fin 5

def fiveSum (f : Letter → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4

theorem sum_letters (f : Letter → ℕ) : (∑ a, f a) = fiveSum f := by
  simp [Fin.sum_univ_succ, fiveSum, add_assoc]

variable {σ : Type*} (step : σ → Letter → σ) (terminal : σ → Letter → Bool)

/-- The first `n` letters update the state. The final letter must be admissible there. -/
def accepts : (n : ℕ) → σ → (Fin (n + 1) → Letter) → Bool
  | 0, s, w => terminal s (w 0)
  | n + 1, s, w => accepts n (step s (w 0)) (Fin.tail w)

/-- Cardinality of an actual set of distinct words, each represented as a function on positions. -/
def wordCount (n : ℕ) (s : σ) : ℕ :=
  (Finset.univ.filter (fun w : Fin (n + 1) → Letter => accepts step terminal n s w)).card

theorem wordCount_zero (s : σ) :
    wordCount step terminal 0 s = fiveSum (fun a => if terminal s a then 1 else 0) := by
  rw [wordCount, Finset.card_filter, ← sum_letters]
  exact (Equiv.funUnique (Fin 1) Letter).sum_comp (fun a => if terminal s a then 1 else 0)

theorem wordCount_succ (n : ℕ) (s : σ) :
    wordCount step terminal (n + 1) s =
      fiveSum (fun a => wordCount step terminal n (step s a)) := by
  rw [wordCount, Finset.card_filter, ← sum_letters]
  let e := Fin.consEquiv (n := n + 1) (fun _ => Letter)
  let weight := fun w : Fin (n + 2) → Letter =>
    if accepts step terminal (n + 1) s w then 1 else (0 : ℕ)
  calc
    (∑ w, weight w) = ∑ aw, weight (e aw) := (e.sum_comp weight).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [wordCount, Finset.card_filter]
      simp only [weight, e, Fin.consEquiv, Equiv.coe_fn_mk, accepts, Fin.cons_zero, Fin.tail_cons]

/-- Dynamic programming for the cardinality of the accepted language at length `n + 1`. -/
def dp : ℕ → σ → ℕ
  | 0, s => fiveSum (fun a => if terminal s a then 1 else 0)
  | n + 1, s => fiveSum (fun a => dp n (step s a))

theorem wordCount_eq_dp (n : ℕ) (s : σ) : wordCount step terminal n s = dp step terminal n s := by
  induction n generalizing s with
  | zero => exact wordCount_zero step terminal s
  | succ n ih => simpa only [dp, ih] using wordCount_succ step terminal n s

end HardinWords

namespace HardinSeries

def initial : ℕ → ℕ
  | 1 => 5
  | 2 => 8
  | 3 => 15
  | 4 => 34
  | 5 => 61
  | 6 => 95
  | 7 => 137
  | 8 => 187
  | 9 => 246
  | _ => 0

def shift (s : ℕ → ℕ) (n k : ℕ) : ℚ :=
  if k ≤ n then (s (n - k) : ℚ) else 0

def delta (n k : ℕ) : ℚ := if n = k then 1 else 0

def numeratorCoeff (n : ℕ) : ℚ :=
  5 * delta n 1 - 12 * delta n 2 + 13 * delta n 3 + 2 * delta n 4 -
  12 * delta n 5 + 3 * delta n 6 + 2 * delta n 7 - delta n 8 + delta n 9

theorem coefficient_identity (s : ℕ → ℕ)
    (hi : ∀ n, n < 10 → s n = initial n)
    (hr : ∀ m, s (m+10) + 6*s (m+8) + s (m+6) = 4*s (m+9) + 4*s (m+7))
    (n : ℕ) :
    (s n : ℚ) - 4 * shift s n 1 + 6 * shift s n 2 - 4 * shift s n 3 + shift s n 4 =
      numeratorCoeff n := by
  by_cases hn : n < 10
  · have h0 : s 0 = 0 := hi 0 (by decide)
    have h1 : s 1 = 5 := hi 1 (by decide)
    have h2 : s 2 = 8 := hi 2 (by decide)
    have h3 : s 3 = 15 := hi 3 (by decide)
    have h4 : s 4 = 34 := hi 4 (by decide)
    have h5 : s 5 = 61 := hi 5 (by decide)
    have h6 : s 6 = 95 := hi 6 (by decide)
    have h7 : s 7 = 137 := hi 7 (by decide)
    have h8 : s 8 = 187 := hi 8 (by decide)
    have h9 : s 9 = 246 := hi 9 (by decide)
    interval_cases n <;> norm_num [shift, numeratorCoeff, delta, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have hz : numeratorCoeff (m + 10) = 0 := by
      simp [numeratorCoeff, delta, show m + 10 ≠ 1 by omega, show m + 10 ≠ 2 by omega,
        show m + 10 ≠ 3 by omega, show m + 10 ≠ 4 by omega, show m + 10 ≠ 5 by omega,
        show m + 10 ≠ 6 by omega, show m + 10 ≠ 7 by omega, show m + 10 ≠ 8 by omega,
        show m + 10 ≠ 9 by omega]
    rw [hz]
    simp only [shift, if_pos (show 1 ≤ m + 10 by omega), if_pos (show 2 ≤ m + 10 by omega),
      if_pos (show 3 ≤ m + 10 by omega), if_pos (show 4 ≤ m + 10 by omega),
      show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega,
      show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega]
    have h : (s (m+10) : ℚ) + 6*(s (m+8) : ℚ) + (s (m+6) : ℚ) =
        4*(s (m+9) : ℚ) + 4*(s (m+7) : ℚ) := by exact_mod_cast hr m
    linarith

open PowerSeries

theorem generating_function (s : ℕ → ℕ)
    (hi : ∀ n, n < 10 → s n = initial n)
    (hr : ∀ m, s (m+10) + 6*s (m+8) + s (m+6) = 4*s (m+9) + 4*s (m+7)) :
    PowerSeries.mk (fun n => (s n : ℚ)) * (1 - X)^4 =
      X * (5 - 12*X + 13*X^2 + 2*X^3 - 12*X^4 + 3*X^5 + 2*X^6 - X^7 + X^8) := by
  let F := PowerSeries.mk (fun n => (s n : ℚ))
  change F * (1 - X)^4 = _
  have hL : F * (1 - X)^4 = F - (4 : ℕ) • (F * X^1) + (6 : ℕ) • (F * X^2) -
        (4 : ℕ) • (F * X^3) + F * X^4 := by
    simp only [nsmul_eq_mul]
    ring
  have hR : (X : PowerSeries ℚ) * (5 - 12*X + 13*X^2 + 2*X^3 - 12*X^4 + 3*X^5 +
        2*X^6 - X^7 + X^8) = (5 : ℕ) • X^1 - (12 : ℕ) • X^2 + (13 : ℕ) • X^3 +
        (2 : ℕ) • X^4 - (12 : ℕ) • X^5 + (3 : ℕ) • X^6 + (2 : ℕ) • X^7 - X^8 + X^9 := by
    simp only [nsmul_eq_mul]
    ring
  have hs (n k : ℕ) : coeff n (F * X^k) = shift s n k := by
    rw [coeff_mul_X_pow']
    simp only [F, coeff_mk, shift]
  rw [hL, hR]
  apply PowerSeries.ext
  intro n
  simp only [map_sub, map_add, map_nsmul, hs, coeff_X_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  simpa only [F, coeff_mk, numeratorCoeff, delta] using coefficient_identity s hi hr n

end HardinSeries

namespace HardinFour

/-- Number of distinct words accepted from the explicit initial pair configuration. -/
theorem distinct_words (n : ℕ) : outputCount (n+1) =
    HardinWords.wordCount advance terminal n initial := by
  rw [HardinWords.wordCount_eq_dp]
  change modelCount n initial = HardinWords.dp advance terminal n initial
  suffices ∀ (P : Config), modelCount n P = HardinWords.dp advance terminal n P from this initial
  induction n with
  | zero => intro P; rfl
  | succ n ih =>
    intro P
    simp only [modelCount, HardinWords.dp, ih]
    rfl

def cubic (k : ℕ) : ℕ := k^3 + 21*k^2 + 230*k + 570

private theorem cubic_rel (k : ℕ) :
    cubic (k+4) + 6*cubic (k+2) + cubic k = 4*cubic (k+3) + 4*cubic (k+1) := by
  unfold cubic
  ring

/-- Six times the count in width k+6 is a cubic, valid for all natural k. -/
private theorem cubic_from_recurrence (s : ℕ → ℕ) (prefix_correct : ∀ n, n < 10 → s n = firstValues[n]!) (recurrence : ∀ k, s (k+10) + 6*s (k+8) + s (k+6) = 4*s (k+9) + 4*s (k+7)) (k : ℕ) : 6 * s (k + 6) = cubic k := by
  let C := fun j : ℕ => 6 * s (j+6) = cubic j
  have all : ∀ n : ℕ, C n ∧ C (n+1) ∧ C (n+2) ∧ C (n+3) := by
    intro n
    induction n with
    | zero =>
      have h6 : s 6 = 95 := (prefix_correct 6 (by decide)).trans (by decide)
      have h7 : s 7 = 137 := (prefix_correct 7 (by decide)).trans (by decide)
      have h8 : s 8 = 187 := (prefix_correct 8 (by decide)).trans (by decide)
      have h9 : s 9 = 246 := (prefix_correct 9 (by decide)).trans (by decide)
      change 6 * s 6 = _ ∧ 6 * s 7 = _ ∧ 6 * s 8 = _ ∧ 6 * s 9 = _
      rw [h6, h7, h8, h9]
      decide
    | succ n ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      refine ⟨h1, h2, h3, ?_⟩
      change 6 * s (n+10) = cubic (n+4)
      change 6 * s (n+6) = cubic n at h0
      change 6 * s (n+7) = cubic (n+1) at h1
      change 6 * s (n+8) = cubic (n+2) at h2
      change 6 * s (n+9) = cubic (n+3) at h3
      have h := recurrence n
      have hp := cubic_rel n
      omega
  exact (all k).1

theorem eventual_cubic (k : ℕ) : 6 * outputCount (k+6) = cubic k :=
  cubic_from_recurrence outputCount prefix_correct recurrence k

end HardinFour

namespace HardinFour

/-- The output word is realized by a nonincreasing continuation of the input column heights.
The last column uses the sentinel on the right. -/
def realizes : (n : ℕ) → Letter → Letter → (Fin (n+1) → Letter) → Prop
  | 0, l, c, w => min c.val (cap l) = (w 0).val
  | n+1, l, c, w => ∃ t : Letter, t ≤ c ∧ min t.val (cap l) = (w 0).val ∧
      realizes n c t (Fin.tail w)

private theorem any_iff (f : Letter → Bool) : anyLetter f = true ↔ ∃ l, f l = true := by
  simp [anyLetter, Fin.exists_fin_succ, or_assoc]

private theorem terminal_iff (P : Config) (b : Letter) :
    terminal P b = true ↔ ∃ l c, P l c = true ∧ min c.val (cap l) = b.val := by
  simp [terminal, any_iff]

private theorem advance_iff (P : Config) (b c t : Letter) : advance P b c t = true ↔
    t ≤ c ∧ ∃ l, P l c = true ∧ min t.val (cap l) = b.val := by
  simp [advance, any_iff]

theorem accepts_iff (n : ℕ) (P : Config) (w : Fin (n+1) → Letter) :
    HardinWords.accepts advance terminal n P w = true ↔ ∃ l c, P l c = true ∧ realizes n l c w := by
  induction n generalizing P with
  | zero => exact terminal_iff P (w 0)
  | succ n ih =>
    change HardinWords.accepts advance terminal n (advance P (w 0)) (Fin.tail w) = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨c, t, hct, hrest⟩
      obtain ⟨hle, l, hmem, hletter⟩ := (advance_iff P (w 0) c t).mp hct
      exact ⟨l, c, hmem, t, hle, hletter, hrest⟩
    · rintro ⟨l, c, hmem, t, hle, hletter, hrest⟩
      exact ⟨c, t, (advance_iff P (w 0) c t).mpr ⟨hle, l, hmem, hletter⟩, hrest⟩

theorem initial_realizes (n : ℕ) (w : Fin (n+1) → Letter) :
    HardinWords.accepts advance terminal n initial w = true ↔ ∃ c, realizes n 4 c w := by
  rw [accepts_iff]
  constructor
  · rintro ⟨l, c, hl, h⟩
    have he : l = 4 := Fin.ext (by simpa [initial] using hl)
    subst l
    exact ⟨c, h⟩
  · rintro ⟨c, h⟩
    exact ⟨4, c, rfl, h⟩

/-- A genuine set of distinct output height words attainable from nonincreasing input heights. -/
noncomputable def heightOutputs (n : ℕ) : Finset (Fin (n+1) → Letter) := by
  classical
  exact Finset.univ.filter (fun w => ∃ c, realizes n 4 c w)

theorem height_output_count (n : ℕ) : outputCount (n+1) = (heightOutputs n).card := by
  classical
  rw [distinct_words]
  unfold HardinWords.wordCount heightOutputs
  congr 1
  ext w
  simp [initial_realizes]

end HardinFour

namespace HardinFour

theorem small_count {n : ℕ} (hn : n < 10) : outputCount n = HardinSeries.initial n := by
  rw [prefix_correct n hn]
  have h : ∀ k : Fin 10, firstValues[k.val]! = HardinSeries.initial k.val := by decide +kernel
  exact h ⟨n, hn⟩

open PowerSeries

theorem generating_function :
    PowerSeries.mk (fun n => (outputCount n : ℚ)) * (1 - X)^4 =
      X * (5 - 12*X + 13*X^2 + 2*X^3 - 12*X^4 + 3*X^5 + 2*X^6 - X^7 + X^8) :=
  HardinSeries.generating_function outputCount (fun _ h => small_count h) recurrence

/-- A220034 expressed by the cardinality of the image in the height model, with zero constant term. -/
noncomputable def imageCount : ℕ → ℕ
  | 0 => 0
  | n+1 => (heightOutputs n).card

theorem imageCount_eq (n : ℕ) : imageCount n = outputCount n := by
  cases n with
  | zero => rfl
  | succ n => exact (height_output_count n).symm

theorem hardin_conjectures :
    (PowerSeries.mk (fun n => (imageCount n : ℚ)) * (1-X)^4 =
      X * (5 - 12*X + 13*X^2 + 2*X^3 - 12*X^4 + 3*X^5 + 2*X^6 - X^7 + X^8)) ∧
    ∀ n : ℕ, 9 < n →
      (imageCount n : ℤ) = 4*(imageCount (n-1) : ℤ) - 6*(imageCount (n-2) : ℤ) +
        4*(imageCount (n-3) : ℤ) - (imageCount (n-4) : ℤ) := by
  simp only [imageCount_eq]
  refine ⟨generating_function, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+10 := ⟨n-10, by omega⟩
  simp only [show k+10-1 = k+9 by omega, show k+10-2 = k+8 by omega,
    show k+10-3 = k+7 by omega, show k+10-4 = k+6 by omega]
  have h : (outputCount (k+10) : ℤ) + 6*(outputCount (k+8) : ℤ) + (outputCount (k+6) : ℤ) =
      4*(outputCount (k+9) : ℤ) + 4*(outputCount (k+7) : ℤ) := by exact_mod_cast recurrence k
  omega

theorem cubic_for_images (k : ℕ) :
    6 * imageCount (k+6) = k^3 + 21*k^2 + 230*k + 570 := by
  rw [imageCount_eq]
  exact eventual_cubic k

end HardinFour


namespace HardinLex

abbrev Grid (r n : ℕ) := Fin r → Fin n → Bool

/-- The ordinary lexicographic order on a line read in increasing index order. -/
abbrev LexLE {k : ℕ} (x y : Fin k → Bool) : Prop := List.ofFn x ≤ List.ofFn y

/-- Rows increase lexicographically downwards and columns decrease lexicographically to the right. -/
def Sorted {r n : ℕ} (A : Grid r n) : Prop :=
  (∀ i k, i ≤ k → LexLE (A i) (A k)) ∧
  (∀ j k, j ≤ k → LexLE (fun i => A i k) (fun i => A i j))

/-- Entries increase down each column and decrease along each row. -/
def MonotoneGrid {r n : ℕ} (A : Grid r n) : Prop :=
  (∀ i k, i ≤ k → ∀ j, A i j ≤ A k j) ∧
  (∀ j k, j ≤ k → ∀ i, A i k ≤ A i j)

private theorem lex_split {k : ℕ} (x y : Fin (k+1) → Bool) :
    LexLE x y ↔ x 0 < y 0 ∨ x 0 = y 0 ∧ LexLE (fun i => x i.succ) (fun i => y i.succ) := by
  unfold LexLE
  rw [List.ofFn_succ (f := x), List.ofFn_succ (f := y)]
  constructor
  · intro h
    rcases lt_or_eq_of_le h with ht | he
    · rcases List.cons_lex_cons_iff.mp ht with hh | ⟨hh, htail⟩
      · exact Or.inl hh
      · exact Or.inr ⟨hh, le_of_lt htail⟩
    · obtain ⟨hh, htail⟩ := List.cons.inj he
      exact Or.inr ⟨hh, le_of_eq htail⟩
  · rintro (hh | ⟨hh, htail⟩)
    · exact le_of_lt (List.Lex.rel hh)
    · rw [hh]
      exact List.cons_le_cons _ htail

private theorem head_le {k : ℕ} {x y : Fin (k+1) → Bool} (h : LexLE x y) : x 0 ≤ y 0 := by
  rcases (lex_split x y).mp h with h | ⟨e, _⟩
  · exact le_of_lt h
  · exact le_of_eq e

private theorem tail_le {k : ℕ} {x y : Fin (k+1) → Bool} (e : x 0 = y 0) (h : LexLE x y) :
    LexLE (fun i => x i.succ) (fun i => y i.succ) := by
  rcases (lex_split x y).mp h with h | ⟨_, h⟩
  · exact False.elim ((ne_of_lt h) e)
  · exact h

private theorem lex_of_pointwise {n : ℕ} (x y : Fin n → Bool) (h : ∀ j, x j ≤ y j) : LexLE x y := by
  induction n with
  | zero => simp [LexLE]
  | succ n ih =>
    apply (lex_split x y).mpr
    rcases lt_or_eq_of_le (h 0) with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, ih _ _ (fun j => h j.succ)⟩

private theorem sorted_to_monotone (r n : ℕ) (A : Grid r n) (h : Sorted A) : MonotoneGrid A := by
  induction r generalizing n with
  | zero =>
    constructor
    · intro i; exact Fin.elim0 i
    · intro j k _ i; exact Fin.elim0 i
  | succ r outer =>
    induction n with
    | zero =>
      constructor
      · intro i k _ j; exact Fin.elim0 j
      · intro j; exact Fin.elim0 j
    | succ n inner =>
      cases corner : A 0 0 with
      | false =>
        have top (j : Fin (n+1)) : A 0 j = false := by
          have hl : A 0 j ≤ A 0 0 :=
            head_le (x := fun i => A i j) (y := fun i => A i 0) (h.2 0 j (Fin.zero_le _))
          rw [corner] at hl
          exact le_antisymm hl (Bool.false_le _)
        let B : Grid r (n+1) := fun i j => A i.succ j
        have hb : Sorted B := by
          constructor
          · intro i k hik
            exact h.1 i.succ k.succ (Fin.succ_le_succ_iff.mpr hik)
          · intro j k hjk
            exact tail_le (x := fun i => A i k) (y := fun i => A i j)
              ((top k).trans (top j).symm) (h.2 j k hjk)
        have hm : MonotoneGrid B := by apply outer; exact hb
        constructor
        · intro i k hik j
          cases i using Fin.cases with
          | zero => rw [top]; exact Bool.false_le _
          | succ i =>
            cases k using Fin.cases with
            | zero => exact False.elim (Nat.not_succ_le_zero _ hik)
            | succ k => exact hm.1 i k (Fin.succ_le_succ_iff.mp hik) j
        · intro j k hjk i
          cases i using Fin.cases with
          | zero => simp only [top, le_refl]
          | succ i => exact hm.2 j k hjk i
      | true =>
        have left (i : Fin (r+1)) : A i 0 = true := by
          have hl : A 0 0 ≤ A i 0 := head_le (x := A 0) (y := A i) (h.1 0 i (Fin.zero_le _))
          rw [corner] at hl
          exact le_antisymm (Bool.le_true _) hl
        let B : Grid (r+1) n := fun i j => A i j.succ
        have hb : Sorted B := by
          constructor
          · intro i k hik
            exact tail_le (x := A i) (y := A k) ((left i).trans (left k).symm) (h.1 i k hik)
          · intro j k hjk
            exact h.2 j.succ k.succ (Fin.succ_le_succ_iff.mpr hjk)
        have hm : MonotoneGrid B := by apply inner; exact hb
        constructor
        · intro i k hik j
          cases j using Fin.cases with
          | zero => simp only [left, le_refl]
          | succ j => exact hm.1 i k hik j
        · intro j k hjk i
          cases j using Fin.cases with
          | zero => rw [left]; exact Bool.le_true _
          | succ j =>
            cases k using Fin.cases with
            | zero => exact False.elim (Nat.not_succ_le_zero _ hjk)
            | succ k => exact hm.2 j k (Fin.succ_le_succ_iff.mp hjk) i

/-- For binary rectangles, the two opposite lexicographic orders force coordinatewise order. -/
theorem sorted_iff_monotone {r n : ℕ} (A : Grid r n) : Sorted A ↔ MonotoneGrid A := by
  refine ⟨sorted_to_monotone r n A, ?_⟩
  intro h
  exact ⟨fun i k hik => lex_of_pointwise _ _ (h.1 i k hik),
    fun j k hjk => lex_of_pointwise _ _ (h.2 j k hjk)⟩

end HardinLex

namespace HardinRaw

/-- With rows numbered from the top, a column of height h has h ones at the bottom. -/
def cell (h : Fin 5) (i : Fin 4) : Bool := decide (4 ≤ i.val + h.val)

/-- A missing neighbor contributes true, the identity for a minimum of bits. -/
def localErode (left current right : Fin 4 → Bool) (i : Fin 4) : Bool :=
  let northwest := if h : 0 < i.val then left ⟨i.val - 1, by omega⟩ else true
  let southeast := if h : i.val + 1 < 4 then right ⟨i.val + 1, h⟩ else true
  current i && left i && right i && northwest && southeast

def erodedHeight (l c t : Fin 5) : Fin 5 :=
  ⟨min c.val (min t.val (HardinFour.cap l)), lt_of_le_of_lt (min_le_left _ _) c.isLt⟩

theorem cell_four : ∀ i : Fin 4, cell 4 i = true := by decide +kernel

theorem erodedHeight_val (l c t : Fin 5) :
    (erodedHeight l c t).val = min c.val (min t.val (HardinFour.cap l)) := rfl

/-- The full column on either side also serves as an absent horizontal neighbor. -/
theorem localErode_columns (l c t : Fin 5) :
    localErode (cell l) (cell c) (cell t) = cell (erodedHeight l c t) := by
  have h : ∀ (l c t : Fin 5) (i : Fin 4),
      localErode (cell l) (cell c) (cell t) i = cell (erodedHeight l c t) i := by decide +kernel
  exact funext (h l c t)

theorem cell_mono_row (h : Fin 5) : Monotone (cell h) := by
  have chk : ∀ (h : Fin 5) (i j : Fin 4), i ≤ j → cell h i ≤ cell h j := by decide +kernel
  exact fun i j hij => chk h i j hij

theorem cell_le_iff : ∀ h k : Fin 5, (∀ i, cell h i ≤ cell k i) ↔ h ≤ k := by decide +kernel

theorem cell_injective : Function.Injective cell := by
  intro h k e
  exact le_antisymm ((cell_le_iff h k).mp (fun i => (congrFun e i).le))
    ((cell_le_iff k h).mp (fun i => (congrFun e.symm i).le))

private def bits (a b c d : Bool) (i : Fin 4) : Bool :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

theorem column_exists_height (col : Fin 4 → Bool) (hc : Monotone col) : ∃ h, col = cell h := by
  have repr : ∀ i, bits (col 0) (col 1) (col 2) (col 3) i = col i := by
    intro i
    obtain ⟨v,hv⟩ := i
    have cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases cases with h | h | h | h <;> subst v <;> rfl
  have chk : ∀ a b c d : Bool,
      (∀ i j : Fin 4, i ≤ j → bits a b c d i ≤ bits a b c d j) →
      ∃ h : Fin 5, ∀ i, bits a b c d i = cell h i := by decide +kernel
  have hm : ∀ i j : Fin 4, i ≤ j →
      bits (col 0) (col 1) (col 2) (col 3) i ≤ bits (col 0) (col 1) (col 2) (col 3) j := by
    intro i j hij
    simpa only [repr] using hc hij
  obtain ⟨h, hh⟩ := chk _ _ _ _ hm
  exact ⟨h, funext (fun i => (repr i).symm.trans (hh i))⟩

end HardinRaw

namespace HardinPath

open HardinFour

/-- Immediately preceding height, with the supplied height at the left boundary. -/
def leftAt {N : ℕ} (l : Letter) (h : Fin N → Letter) (i : Fin N) : Letter :=
  if _ : 0 < i.val then h ⟨i.val-1, by omega⟩ else l

/-- Immediately following height, with four at the right boundary. -/
def rightAt {N : ℕ} (h : Fin N → Letter) (i : Fin N) : Letter :=
  if hi : i.val+1 < N then h ⟨i.val+1, hi⟩ else 4

def outWordWith {N : ℕ} (l : Letter) (h : Fin N → Letter) (i : Fin N) : Letter :=
  ⟨min (min (h i).val (rightAt h i).val) (cap (leftAt l h i)),
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (h i).isLt⟩

/-- Column heights of the output in the original boundary convention. -/
def outWord {N : ℕ} (h : Fin N → Letter) : Fin N → Letter := outWordWith 4 h

private theorem left_zero {n : ℕ} (l : Letter) (h : Fin (n+1) → Letter) :
    leftAt l h 0 = l := by simp [leftAt]

private theorem left_succ {n : ℕ} (l : Letter) (h : Fin (n+2) → Letter)
    (i : Fin (n+1)) : leftAt l h i.succ = leftAt (h 0) (Fin.tail h) i := by
  cases i using Fin.cases with
  | zero => simp [leftAt]
  | succ i => simp [leftAt, Fin.val_succ, Fin.tail]

private theorem right_succ {n : ℕ} (h : Fin (n+2) → Letter) (i : Fin (n+1)) :
    rightAt h i.succ = rightAt (Fin.tail h) i := by
  by_cases hi : i.val+1 < n+1
  · have hh : i.val+1+1 < n+2 := by omega
    simp [rightAt, Fin.val_succ, hh, hi, Fin.tail]
  · have hh : ¬ i.val+1+1 < n+2 := by omega
    simp [rightAt, Fin.val_succ, hh, hi]

private theorem out_succ {n : ℕ} (l : Letter) (h : Fin (n+2) → Letter) (i : Fin (n+1)) :
    outWordWith l h i.succ = outWordWith (h 0) (Fin.tail h) i := by
  apply Fin.ext
  simp only [outWordWith, right_succ, left_succ]
  rfl

private theorem out_single (l : Letter) (h : Fin 1 → Letter) :
    (outWordWith l h 0).val = min (h 0).val (cap l) := by
  change min (min (h 0).val (rightAt h 0).val) (cap (leftAt l h 0)) = _
  rw [left_zero]
  have hh : rightAt h 0 = 4 := by simp [rightAt]
  rw [hh]
  have hb : (h 0).val ≤ 4 := by have := (h 0).isLt; omega
  rw [show (4 : Letter).val = 4 by decide, min_eq_left hb]

private theorem out_head {n : ℕ} (l : Letter) (h : Fin (n+2) → Letter)
    (hdec : (Fin.tail h) 0 ≤ h 0) :
    (outWordWith l h 0).val = min ((Fin.tail h) 0).val (cap l) := by
  change min (min (h 0).val (rightAt h 0).val) (cap (leftAt l h 0)) = _
  rw [left_zero]
  have hh : rightAt h 0 = (Fin.tail h) 0 := by
    have hp : 0+1 < n+2 := by omega
    simp [rightAt, Fin.tail, hp]
  rw [hh, min_eq_right (show ((Fin.tail h) 0).val ≤ (h 0).val from hdec)]

private theorem anti_cons {n : ℕ} {c : Letter} {g : Fin (n+1) → Letter}
    (hfirst : g 0 ≤ c) (ha : Antitone g) : Antitone (Fin.cons c g) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact le_rfl
    | succ j => simpa using (ha (Fin.zero_le j)).trans hfirst
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (Nat.not_succ_le_zero i.val hij)
    | succ j => simpa using ha (Fin.succ_le_succ_iff.mp hij)

private theorem tail_dec {n : ℕ} {h : Fin (n+2) → Letter} (ha : Antitone h) :
    (Fin.tail h) 0 ≤ h 0 := ha (Fin.zero_le _)

theorem realizes_with_path (n : ℕ) (l c : Letter) (w : Fin (n+1) → Letter) :
    realizes n l c w ↔ ∃ h : Fin (n+1) → Letter,
      h 0 = c ∧ Antitone h ∧ outWordWith l h = w := by
  induction n generalizing l c with
  | zero =>
    constructor
    · intro hw
      refine ⟨fun _ => c, rfl, fun _ _ _ => le_rfl, ?_⟩
      funext i
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst i
      apply Fin.ext
      rw [out_single]
      exact hw
    · rintro ⟨h, h0, _, hw⟩
      change min c.val (cap l) = (w 0).val
      rw [← h0, ← out_single l h, hw]
  | succ n ih =>
    constructor
    · rintro ⟨t, htc, hw0, hrest⟩
      obtain ⟨g, hg0, hag, hwg⟩ := (ih c t (Fin.tail w)).mp hrest
      have hgc : g 0 ≤ c := by simpa only [hg0] using htc
      refine ⟨Fin.cons c g, Fin.cons_zero _ _, anti_cons hgc hag, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero =>
        apply Fin.ext
        rw [out_head l (Fin.cons c g) (tail_dec (anti_cons hgc hag))]
        simpa only [Fin.tail_cons, hg0] using hw0
      | succ i =>
        rw [out_succ, Fin.cons_zero, Fin.tail_cons]
        exact congrFun hwg i
    · rintro ⟨h, h0, ha, hw⟩
      refine ⟨(Fin.tail h) 0, h0 ▸ tail_dec ha, ?_, ?_⟩
      · rw [← out_head l h (tail_dec ha), hw]
      · apply (ih c ((Fin.tail h) 0) (Fin.tail w)).mpr
        refine ⟨Fin.tail h, rfl, fun i j hij => ha (Fin.succ_le_succ_iff.mpr hij), ?_⟩
        funext i
        rw [← h0, ← out_succ l h i]
        exact congrFun hw i.succ

theorem realizes_iff_path (n : ℕ) (w : Fin (n+1) → Letter) :
    (∃ c, realizes n 4 c w) ↔
      ∃ h : Fin (n+1) → Letter, Antitone h ∧ outWord h = w := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h, _, ha, hw⟩ := (realizes_with_path n 4 c w).mp hc
    exact ⟨h, ha, hw⟩
  · rintro ⟨h, ha, hw⟩
    exact ⟨h 0, (realizes_with_path n 4 (h 0) w).mpr ⟨h, rfl, ha, hw⟩⟩

end HardinPath

namespace HardinRaw

/-- An absent left column consists of ones, the neutral value for the minimum of bits. -/
def leftCol {n : ℕ} (A : Fin 4 → Fin n → Bool) (j : Fin n) (i : Fin 4) : Bool :=
  if h : 0 < j.val then A i ⟨j.val - 1, by omega⟩ else true

def rightCol {n : ℕ} (A : Fin 4 → Fin n → Bool) (j : Fin n) (i : Fin 4) : Bool :=
  if h : j.val + 1 < n then A i ⟨j.val + 1, h⟩ else true

def erode {n : ℕ} (A : Fin 4 → Fin n → Bool) (i : Fin 4) (j : Fin n) : Bool :=
  localErode (leftCol A j) (fun r => A r j) (rightCol A j) i

/-- The cell itself, its two horizontal neighbors, and its two main-diagonal neighbors. -/
def Near {n : ℕ} (i i' : Fin 4) (j j' : Fin n) : Prop :=
  (i' = i ∧ (j' = j ∨ j'.val + 1 = j.val ∨ j'.val = j.val + 1)) ∨
  (i'.val + 1 = i.val ∧ j'.val + 1 = j.val) ∨
  (i'.val = i.val + 1 ∧ j'.val = j.val + 1)

instance {n : ℕ} (i i' : Fin 4) (j j' : Fin n) : Decidable (Near i i' j j') := by
  unfold Near
  infer_instance

def minArray {n : ℕ} (A : Fin 4 → Fin n → Bool) (i : Fin 4) (j : Fin n) : Bool :=
  decide (∀ i' : Fin 4, ∀ j' : Fin n, Near i i' j j' → A i' j' = true)

private theorem prev_true {m : ℕ} (p : Fin m → Bool) (j : Fin m) :
    (if h : 0 < j.val then p ⟨j.val - 1, by omega⟩ else true) = true ↔
      ∀ k : Fin m, k.val + 1 = j.val → p k = true := by
  by_cases hj : 0 < j.val
  · rw [dif_pos hj]
    constructor
    · intro hp k hk
      have heq : k = ⟨j.val - 1, by omega⟩ := Fin.ext (by change k.val = j.val - 1; omega)
      rw [heq]
      exact hp
    · intro hp
      apply hp
      change j.val - 1 + 1 = j.val
      omega
  · rw [dif_neg hj]
    exact ⟨fun _ k hk => by omega, fun _ => rfl⟩

private theorem next_true {m : ℕ} (p : Fin m → Bool) (j : Fin m) :
    (if hj : j.val + 1 < m then p ⟨j.val + 1, hj⟩ else true) = true ↔
      ∀ k : Fin m, k.val = j.val + 1 → p k = true := by
  by_cases hj : j.val + 1 < m
  · rw [dif_pos hj]
    constructor
    · intro hp k hk
      have heq : k = ⟨j.val + 1, hj⟩ := Fin.ext hk
      rw [heq]
      exact hp
    · intro hp
      exact hp ⟨j.val + 1, hj⟩ rfl
  · rw [dif_neg hj]
    exact ⟨fun _ k hk => by have := k.isLt; omega, fun _ => rfl⟩

private theorem leftCol_true {n : ℕ} (A : Fin 4 → Fin n → Bool) (j : Fin n) (i : Fin 4) :
    leftCol A j i = true ↔ ∀ k : Fin n, k.val + 1 = j.val → A i k = true :=
  prev_true (A i) j

private theorem rightCol_true {n : ℕ} (A : Fin 4 → Fin n → Bool) (j : Fin n) (i : Fin 4) :
    rightCol A j i = true ↔ ∀ k : Fin n, k.val = j.val + 1 → A i k = true :=
  next_true (A i) j

private theorem localErode_true (left current right : Fin 4 → Bool) (i : Fin 4) :
    localErode left current right i = true ↔
      current i = true ∧ left i = true ∧ right i = true ∧
      (∀ k : Fin 4, k.val + 1 = i.val → left k = true) ∧
      (∀ k : Fin 4, k.val = i.val + 1 → right k = true) := by
  simp only [localErode, Bool.and_eq_true, prev_true, next_true, and_assoc]

theorem erode_eq_minArray {n : ℕ} (A : Fin 4 → Fin n → Bool) : erode A = minArray A := by
  funext i j
  rw [Bool.eq_iff_iff]
  simp only [erode, localErode_true, leftCol_true, rightCol_true, minArray, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hl, hr, hnw, hse⟩ i' j' h
    rcases h with ⟨hi, hj | hj | hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · simpa only [hi, hj] using hc
    · simpa only [hi] using hl j' hj
    · simpa only [hi] using hr j' hj
    · exact hnw i' hi j' hj
    · exact hse i' hi j' hj
  · intro h
    exact ⟨h i j (Or.inl ⟨rfl, Or.inl rfl⟩),
      fun k hk => h i k (Or.inl ⟨rfl, Or.inr (Or.inl hk)⟩),
      fun k hk => h i k (Or.inl ⟨rfl, Or.inr (Or.inr hk)⟩),
      fun r hr k hk => h r k (Or.inr (Or.inl ⟨hr, hk⟩)),
      fun r hr k hk => h r k (Or.inr (Or.inr ⟨hr, hk⟩))⟩

end HardinRaw

namespace HardinRaw

open HardinFour

/-- Bottom-aligned one bits in every column. -/
def encode {n : ℕ} (h : Fin n → Letter) : HardinLex.Grid 4 n := fun i j => cell (h j) i

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro h k he
  funext j
  apply cell_injective
  funext i
  exact congrFun (congrFun he i) j

theorem sorted_encode_iff {n : ℕ} (h : Fin n → Letter) :
    HardinLex.Sorted (encode h) ↔ Antitone h := by
  rw [HardinLex.sorted_iff_monotone]
  constructor
  · intro hm a b hab
    exact (cell_le_iff (h b) (h a)).mp (hm.2 a b hab)
  · intro hanti
    constructor
    · intro i k hik j
      exact cell_mono_row (h j) hik
    · intro a b hab
      exact (cell_le_iff (h b) (h a)).mpr (hanti hab)

/-- The input matrix has a unique nonincreasing vector of column heights. -/
theorem sorted_iff_heights {n : ℕ} (A : HardinLex.Grid 4 n) :
    HardinLex.Sorted A ↔ ∃ h : Fin n → Letter, Antitone h ∧ encode h = A := by
  constructor
  · intro hs
    have hm := (HardinLex.sorted_iff_monotone A).mp hs
    have hex (j : Fin n) : ∃ h : Letter, (fun i => A i j) = cell h :=
      column_exists_height _ (fun i k hik => hm.1 i k hik j)
    choose h hh using hex
    have he : encode h = A := by
      funext i j
      exact (congrFun (hh j) i).symm
    exact ⟨h, (sorted_encode_iff h).mp (by simpa only [he] using hs), he⟩
  · rintro ⟨h, hanti, rfl⟩
    exact (sorted_encode_iff h).mpr hanti

private theorem left_encode {n : ℕ} (h : Fin n → Letter) (j : Fin n) :
    leftCol (encode h) j = cell (HardinPath.leftAt 4 h j) := by
  funext i
  by_cases hj : 0 < j.val
  · simp [leftCol, HardinPath.leftAt, encode, hj]
  · simp [leftCol, HardinPath.leftAt, hj, cell_four]

private theorem right_encode {n : ℕ} (h : Fin n → Letter) (j : Fin n) :
    rightCol (encode h) j = cell (HardinPath.rightAt h j) := by
  funext i
  by_cases hj : j.val+1 < n
  · simp [rightCol, HardinPath.rightAt, encode, hj]
  · simp [rightCol, HardinPath.rightAt, hj, cell_four]

/-- The cellwise minimum on raw binary matrices commutes with the height formula. -/
theorem minArray_encode {n : ℕ} (h : Fin n → Letter) :
    minArray (encode h) = encode (HardinPath.outWord h) := by
  rw [← erode_eq_minArray]
  funext i j
  change localErode (leftCol (encode h) j) (cell (h j)) (rightCol (encode h) j) i = _
  rw [left_encode, right_encode, localErode_columns]
  change cell (erodedHeight _ _ _) i = cell (HardinPath.outWord h j) i
  have he : erodedHeight (HardinPath.leftAt 4 h j) (h j) (HardinPath.rightAt h j) =
      HardinPath.outWord h j := by
    apply Fin.ext
    simp [erodedHeight, HardinPath.outWord, HardinPath.outWordWith, Nat.min_assoc]
  rw [he]

/-- The actual image of the set of lexicographically sorted four-row binary arrays
under the in-bounds five-cell minimum map. -/
noncomputable def rawImages (n : ℕ) : Finset (HardinLex.Grid 4 n) := by
  classical
  exact (Finset.univ.filter (fun A => HardinLex.Sorted A)).image minArray

theorem rawImages_eq (n : ℕ) : rawImages (n+1) = (heightOutputs n).image encode := by
  classical
  ext B
  simp only [rawImages, heightOutputs, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, hs, rfl⟩
    obtain ⟨h, hanti, rfl⟩ := (sorted_iff_heights A).mp hs
    exact ⟨HardinPath.outWord h, (HardinPath.realizes_iff_path n _).mpr ⟨h, hanti, rfl⟩,
      (minArray_encode h).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h, hanti, rfl⟩ := (HardinPath.realizes_iff_path n w).mp hw
    exact ⟨encode h, (sorted_encode_iff h).mpr hanti, minArray_encode h⟩

noncomputable def rawCount (n : ℕ) : ℕ := (rawImages n).card

theorem rawCount_pos {n : ℕ} (hn : 0 < n) : rawCount n = imageCount n := by
  cases n with
  | zero => omega
  | succ n =>
    change (rawImages (n+1)).card = (heightOutputs n).card
    rw [rawImages_eq]
    exact Finset.card_image_of_injective _ encode_injective

open PowerSeries

/-- The two conjectures for the original raw binary arrays with OEIS offset one. -/
theorem A220034 :
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (rawCount n : ℚ)) * (1-X)^4 =
      X * (5 - 12*X + 13*X^2 + 2*X^3 - 12*X^4 + 3*X^5 + 2*X^6 - X^7 + X^8)) ∧
    ∀ n : ℕ, 9 < n →
      (rawCount n : ℤ) = 4*(rawCount (n-1) : ℤ) - 6*(rawCount (n-2) : ℤ) +
        4*(rawCount (n-3) : ℤ) - (rawCount (n-4) : ℤ) := by
  have normalized (n : ℕ) : (if n = 0 then (0 : ℚ) else (rawCount n : ℚ)) = (imageCount n : ℚ) := by
    cases n with
    | zero => rfl
    | succ n => simp [rawCount_pos]
  constructor
  · simp_rw [normalized]
    exact hardin_conjectures.1
  · intro n hn
    rw [rawCount_pos (by omega : 0 < n), rawCount_pos (by omega : 0 < n-1),
      rawCount_pos (by omega : 0 < n-2), rawCount_pos (by omega : 0 < n-3),
      rawCount_pos (by omega : 0 < n-4)]
    exact hardin_conjectures.2 n hn

theorem raw_cubic (k : ℕ) : 6 * rawCount (k+6) = k^3 + 21*k^2 + 230*k + 570 := by
  rw [rawCount_pos (by omega : 0 < k+6)]
  exact cubic_for_images k

end HardinRaw

/-- Conservation of the cardinality of the literal source image. -/
private theorem hardin_raw_target (n : ℕ) : OMA.S_oeis_a220034.a n = HardinRaw.rawCount n := by
  rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a220034.main := by
  simp only [hardin_raw_target]
  refine ⟨HardinRaw.A220034.1, HardinRaw.A220034.2, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k+6 := ⟨n-6, by omega⟩
  have hk : 6*(HardinRaw.rawCount (k+6) : ℤ) =
      (k : ℤ)^3 + 21*(k : ℤ)^2 + 230*(k : ℤ) + 570 := by
    exact_mod_cast HardinRaw.raw_cubic k
  rw [hk]
  push_cast
  ring

