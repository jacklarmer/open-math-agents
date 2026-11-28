import FormalConjectures.ErdosProblems.«142»
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A logarithmic saving for the upper error of the diagonal mixed van der Waerden number

Write `w₂(k;k)` for the least interval length forcing the mixed progression pattern
`(k,2,…,2)` in every `k`-coloring. On odd composite lengths, the positive part of
`w₂(k;k) − (k−2)(k−1)` is eventually at most `1021 √(k / log k)`. Along primes
`p` with `p+2` composite, the signed difference `w₂(p+2;p+2) − p(p+1)` is
`O(√(p / log p))`. This prime subfamily is unbounded.

The proof applies a Selberg upper-bound sieve to a translated interval of possible
gap lengths and chooses an integer cutoff near `√(k log k)`.

Maran, Reddy, Sharma and Tripathi, *A class of mixed van der Waerden numbers*,
Rocky Mountain J. Math. 48 (2018), Theorems 2.1 and 2.3 and Conjecture 4.1,
https://doi.org/10.1216/RMJ-2018-48-3-885. Their lower construction gives a
signed excess of at least 3 on the prime subfamily. The conjectured exact value
there is 3.
-/

namespace E142Sublinear

def Hits (k N : ℕ) (B : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → a+(k-1)*d ≤ N → ∃ j < k, a+j*d ∈ B

noncomputable def point (B : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < B.card then B.orderEmbOfFin rfl ⟨i,hi⟩ else 0

noncomputable def gap (B : Finset ℕ) (i : ℕ) : ℕ := point B (i+1)-point B i

theorem point_mem {B : Finset ℕ} {i : ℕ} (hi : i < B.card) : point B i ∈ B := by
  simp only [point, dif_pos hi]
  exact B.orderEmbOfFin_mem rfl _

theorem point_strict {B : Finset ℕ} {i j : ℕ} (hij : i < j) (hj : j < B.card) :
    point B i < point B j := by
  have hi : i < B.card := hij.trans hj
  simp only [point, dif_pos hi, dif_pos hj]
  exact (B.orderEmbOfFin rfl).strictMono (show (⟨i,hi⟩ : Fin B.card) < ⟨j,hj⟩ from hij)

theorem exists_index {B : Finset ℕ} {v : ℕ} (hv : v ∈ B) :
    ∃ i < B.card, point B i = v := by
  have hv' : v ∈ Set.range (B.orderEmbOfFin rfl) := by
    rwa [B.range_orderEmbOfFin rfl]
  obtain ⟨i,hi⟩ := hv'
  exact ⟨i.val,i.isLt,by simpa only [point,dif_pos i.isLt] using hi⟩

theorem gap_le_of_hits {k N : ℕ} {B : Finset ℕ} (hk : 2 ≤ k) (hb : B ⊆ Finset.Icc 1 N)
    (hc : Hits k N B) {i : ℕ} (hi : i+1 < B.card) : gap B i ≤ k := by
  by_contra! hbad
  unfold gap at hbad
  have hend := (Finset.mem_Icc.mp (hb (point_mem hi))).2
  obtain ⟨j,hj,hmem⟩ := hc (point B i+1) 1 (by omega) (by omega) (by omega)
  obtain ⟨t,ht,he⟩ := exists_index hmem
  by_cases hti : t ≤ i
  · rcases hti.eq_or_lt with rfl | hlt
    · omega
    · have := point_strict (B:=B) hlt (by omega)
      omega
  · rcases (show i+1 ≤ t by omega).eq_or_lt with heq | hlt
    · rw [← heq] at he
      omega
    · have := point_strict (B:=B) hlt ht
      omega

noncomputable def mixedThreshold (k : ℕ) : ℕ :=
  sInf {N : ℕ | k ≤ N ∧ Erdos142.r k N ≤ N-k}

end E142Sublinear

namespace E142Sublinear

theorem Hits.mono {k N : ℕ} {B C : Finset ℕ} (H : Hits k N B) (hBC : B ⊆ C) :
    Hits k N C := by
  intro s d hs hd he
  obtain ⟨j,hj,hm⟩ := H s d hs hd he
  exact ⟨j,hj,hBC hm⟩

theorem pad_cover {k N : ℕ} {B : Finset ℕ} (hN : k-1 ≤ N)
    (hB : B ⊆ Finset.Icc 1 N) (hcard : B.card ≤ k-1) (H : Hits k N B) :
    ∃ C ⊆ Finset.Icc 1 N, C.card = k-1 ∧ Hits k N C := by
  obtain ⟨C,hBC,hC,hc⟩ := Finset.exists_subsuperset_card_eq hB hcard
    (show k-1 ≤ (Finset.Icc 1 N).card by rwa [Nat.card_Icc])
  exact ⟨C,hC,hc,H.mono hBC⟩

theorem hits_complement_of_free {k N : ℕ} {S : Finset ℕ} (hk : 2 ≤ k)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : Hits k N (Finset.Icc 1 N \ S) := by
  intro a d ha hd he
  by_contra hn
  let P := (Finset.range k).image (fun i => a+i*d)
  have hinj : Function.Injective (fun i : ℕ => a+i*d) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hAP : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨a,d,?_,?_⟩
    · simp [P,Finset.card_image_of_injective _ hinj]
    · ext x
      simp [P]
  have hsub : (P : Set ℕ) ⊆ (S : Set ℕ) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show t ∈ P from ht)
    have hl := Finset.mem_range.mp hi
    have hle := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    by_contra hbad
    exact hn ⟨i,hl,Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega),hbad⟩⟩
  have hlt : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 1 < k by omega)
  exact hlt.not_ge (hf P hsub hAP)

theorem r_le_of_no_small_cover {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N)
    (hn : ∀ B ⊆ Finset.Icc 1 N, B.card ≤ k-1 → ¬Hits k N B) :
    Erdos142.r k N ≤ N-k := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S,hS,hf,rfl⟩
  by_contra! hcard
  have hbc : (Finset.Icc 1 N \ S).card ≤ k-1 := by
    rw [Finset.card_sdiff_of_subset hS,Nat.card_Icc]
    omega
  exact hn _ Finset.sdiff_subset hbc (hits_complement_of_free hk hf)

theorem mixedThreshold_le_of_r {k N : ℕ} (hk : k ≤ N) (hr : Erdos142.r k N ≤ N-k) :
    mixedThreshold k ≤ N := Nat.sInf_le (show N ∈ {n : ℕ | k ≤ n ∧ Erdos142.r k n ≤ n-k}
      from ⟨hk,hr⟩)

end E142Sublinear

namespace E142Sublinear

def diagonalBase (k : ℕ) : ℕ := (k-2)*(k-1)

theorem diagonalBase_eq {k : ℕ} (hk : 3 ≤ k) :
    diagonalBase k = (k-3)*k + 2 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
  subst k
  simp [diagonalBase, Nat.add_comm 3 t]
  ring

theorem length_le_diagonalBase {k : ℕ} (hk : 5 ≤ k) : k ≤ diagonalBase k := by
  rw [diagonalBase_eq (by omega)]
  have h := Nat.mul_le_mul_right k (show 1 ≤ k-3 by omega)
  simp only [one_mul] at h
  omega

end E142Sublinear

namespace E142Sublinear

def block (k t : ℕ) : Finset ℕ := Finset.Ico (t*k+1) ((t+1)*k+1)

lemma sum_block_card (H : Finset ℕ) (k B : ℕ) :
    (∑ t ∈ Finset.range B, (H ∩ block k t).card) = (H ∩ Finset.Icc 1 (B*k)).card := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hcut : Finset.Icc 1 ((B+1)*k) = Finset.Icc 1 (B*k) ∪ block k B := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc, block, Finset.mem_Ico, Nat.add_mul, Nat.one_mul]
      omega
    have hd : Disjoint (H ∩ Finset.Icc 1 (B*k)) (H ∩ block k B) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have hb := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2).2
      have hl := (Finset.mem_Ico.mp (Finset.mem_inter.mp hy).2).1
      omega
    rw [Finset.sum_range_succ, ih, hcut, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hd]

theorem block_budget {k : ℕ} (hk : 3 ≤ k) (H : Finset ℕ) (hc : H.card = k-1)
    (hh : ∀ t < k-3, (H ∩ block k t).Nonempty) :
    (∑ t ∈ Finset.range (k-3), ((H ∩ block k t).card-1)) +
      (H \ Finset.Icc 1 ((k-3)*k)).card = 2 := by
  have split : (∑ t ∈ Finset.range (k-3), ((H ∩ block k t).card-1)) + (k-3) =
      (∑ t ∈ Finset.range (k-3), (H ∩ block k t).card) := by
    conv_lhs => rhs; rw [show k-3 = ∑ _t ∈ Finset.range (k-3), (1:ℕ) by simp]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have := Finset.card_pos.mpr (hh t (Finset.mem_range.mp ht))
    omega
  rw [sum_block_card] at split
  have := Finset.card_sdiff_add_card_inter H (Finset.Icc 1 ((k-3)*k))
  omega

theorem heavy_block_count {k : ℕ} (hk : 3 ≤ k) (H : Finset ℕ) (hc : H.card = k-1)
    (hh : ∀ t < k-3, (H ∩ block k t).Nonempty) :
    ((Finset.range (k-3)).filter fun t => 1 < (H ∩ block k t).card).card ≤ 2 := by
  have budget := block_budget hk H hc hh
  calc
    _ = ∑ t ∈ Finset.range (k-3), (if 1 < (H ∩ block k t).card then 1 else 0) := by simp
    _ ≤ ∑ t ∈ Finset.range (k-3), ((H ∩ block k t).card-1) := by
      apply Finset.sum_le_sum
      intro t _
      split <;> omega
    _ ≤ 2 := by omega

theorem heavy_holes_and_tail {k : ℕ} (hk : 3 ≤ k) (H : Finset ℕ) (hc : H.card = k-1)
    (hh : ∀ t < k-3, (H ∩ block k t).Nonempty) :
    (∑ t ∈ (Finset.range (k-3)).filter (fun t => 1 < (H ∩ block k t).card),
      (H ∩ block k t).card) + (H \ Finset.Icc 1 ((k-3)*k)).card ≤ 4 := by
  let T := (Finset.range (k-3)).filter (fun t => 1 < (H ∩ block k t).card)
  change (∑ t ∈ T, (H ∩ block k t).card) + _ ≤ _
  have hcount : T.card ≤ 2 := heavy_block_count hk H hc hh
  have hdecomp : (∑ t ∈ T, ((H ∩ block k t).card-1)) + T.card =
      ∑ t ∈ T, (H ∩ block k t).card := by
    conv_lhs => rhs; rw [show T.card = ∑ _t ∈ T, (1:ℕ) by simp]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have := (Finset.mem_filter.mp ht).2
    omega
  have hcost : (∑ t ∈ T, ((H ∩ block k t).card-1)) ≤
      ∑ t ∈ Finset.range (k-3), ((H ∩ block k t).card-1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
  have := block_budget hk H hc hh
  omega

theorem tail_holes_le_two {k : ℕ} (hk : 3 ≤ k) (H : Finset ℕ) (hc : H.card = k-1)
    (hh : ∀ t < k-3, (H ∩ block k t).Nonempty) :
    (H \ Finset.Icc 1 ((k-3)*k)).card ≤ 2 := by
  have := block_budget hk H hc hh
  omega


/-- Starts whose forward window exceeds the interval or meets an exception. -/
def badStarts (B q : ℕ) (E : Finset ℕ) : Finset ℕ :=
  (Finset.range B).filter (fun t => B < t+q ∨ ∃ e ∈ E, t ≤ e ∧ e < t+q)

theorem card_badStarts_le (B q : ℕ) (E : Finset ℕ) :
    (badStarts B q E).card ≤ q + E.card*q := by
  let edge := Finset.Ico (B+1-q) B
  let window (e : ℕ) := Finset.Ico (e+1-q) (e+1)
  have cover : badStarts B q E ⊆ edge ∪ E.biUnion window := by
    intro t ht
    obtain ⟨hstart, hbad⟩ := Finset.mem_filter.mp ht
    have hlt := Finset.mem_range.mp hstart
    rcases hbad with he | ⟨e, he, hlo, hhi⟩
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_Ico.mpr (by omega)⟩)
  have hedge : edge.card ≤ q := by
    simp only [edge, Nat.card_Ico]
    omega
  have hw (e : ℕ) : (window e).card ≤ q := by
    simp only [window, Nat.card_Ico]
    omega
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hedge (Finset.card_biUnion_le_card_mul E window q (fun e _ => hw e))))

theorem card_badStarts_le_three (B q : ℕ) (E : Finset ℕ) (hE : E.card ≤ 2) :
    (badStarts B q E).card ≤ 3*q := by
  have := Nat.mul_le_mul_right q hE
  have := card_badStarts_le B q E
  omega


lemma window_card_of_singletons {H : Finset ℕ} {k t d : ℕ}
    (hone : ∀ j < d, (H ∩ block k (t+j)).card = 1) :
    (H ∩ Finset.Ico (t*k+1) (t*k+1+k*d)).card = d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (fun j hj => hone j (by omega))
    have hlast := hone d (by omega)
    have hstart : (t+d)*k+1 = t*k+1+k*d := by ring
    have hstop : (t+d+1)*k+1 = t*k+1+k*(d+1) := by ring
    rw [block, hstart, hstop] at hlast
    have hle : t*k+1+k*d ≤ t*k+1+k*(d+1) := by rw [Nat.mul_succ]; omega
    rw [← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right (t*k+1) (k*d)) hle,
      Finset.inter_union_distrib_left, Finset.card_union_of_disjoint, hprev, hlast]
    exact (Finset.Ico_disjoint_Ico_consecutive _ _ _).mono
      Finset.inter_subset_right Finset.inter_subset_right

lemma window_mod_injective {k d N s : ℕ} {H : Finset ℕ} (hk : 0 < k) (_hd : 0 < d)
    (hs : 1 ≤ s) (hend : s+k*d ≤ N+1)
    (hits : ∀ a : ℕ, 1 ≤ a → a+(k-1)*d ≤ N → ∃ i : ℕ, i < k ∧ a+i*d ∈ H)
    (hc : (H ∩ Finset.Ico s (s+k*d)).card = d) :
    Set.InjOn (fun x : ℕ => x%d) (↑(H ∩ Finset.Ico s (s+k*d)) : Set ℕ) := by
  let W := H ∩ Finset.Ico s (s+k*d)
  have hsplit : (k-1)*d + d = k*d := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega]
  have inj : Set.InjOn (fun r : ℕ => (s+r)%d) (↑(Finset.range d) : Set ℕ) := by
    intro a ha b hb he
    have he' : a % d = b % d := Nat.ModEq.add_left_cancel' s he
    simpa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha), Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using he'
  have hsub : (Finset.range d).image (fun r => (s+r)%d) ⊆ W.image (fun x => x%d) := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    have hj' := Finset.mem_range.mp hj
    obtain ⟨i, hi, hh⟩ := hits (s+j) (by omega) (by omega)
    have hi' := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    exact Finset.mem_image.mpr ⟨s+j+i*d, Finset.mem_inter.mpr ⟨hh, Finset.mem_Ico.mpr (by omega)⟩, by simp⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn inj, Finset.card_range] at hcard
  apply Finset.card_image_iff.mp
  exact Nat.le_antisymm Finset.card_image_le (hc.trans_le hcard)


private lemma forbid_jump {k N d t x l : ℕ} {H : Finset ℕ}
    (hk : 0 < k) (hd : 2 ≤ d) (ht : (t+d)*k ≤ N)
    (HH : Hits k N H) (hc : ∀ j < d, (H ∩ block k (t+j)).card = 1)
    (hx : x ∈ H ∩ block k t) (hl : 0 < l) (hlk : l ≤ k) (hdiv : d ∣ l) :
    x+l ∉ H := by
  have hend : t*k+1+k*d ≤ N+1 := by
    rw [Nat.add_mul, Nat.mul_comm d k] at ht
    omega
  have inj := window_mod_injective hk (by omega : 0 < d) (Nat.le_add_left 1 (t*k)) hend
    (fun a ha he => HH a d ha (by omega) he) (window_card_of_singletons hc)
  have hxI := Finset.mem_Ico.mp (Finset.mem_inter.mp hx).2
  rw [Nat.succ_mul] at hxI
  have htwo := Nat.mul_le_mul_left k hd
  rw [Nat.mul_two] at htwo
  intro hy
  have heq : x = x+l := inj (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
      Finset.mem_Ico.mpr (by omega)⟩)
    (Finset.mem_inter.mpr ⟨hy, Finset.mem_Ico.mpr (by omega)⟩)
    (by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv])
  omega

private lemma different_blocks {k t u x : ℕ} (ht : x ∈ block k t) (hu : x ∈ block k u) : t=u := by
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp ht
  obtain ⟨hl',hr'⟩ := Finset.mem_Ico.mp hu
  by_contra h
  rcases lt_or_gt_of_ne h with h₁ | h₂
  · have : (t+1)*k ≤ u*k := Nat.mul_le_mul_right k h₁
    omega
  · have : (u+1)*k ≤ t*k := Nat.mul_le_mul_right k h₂
    omega

/-- A hole is exceptional if there is another hole at either of the two largest possible gaps. -/
theorem long_start_count {k N : ℕ} (hk : 5 ≤ k) (ho : k%2=1) (hN : (k-3)*k ≤ N)
    (H : Finset ℕ) (hcard : H.card=k-1) (HH : Hits k N H) :
    (H.filter (fun a => a+k ∈ H ∨ a+(k-1) ∈ H)).card ≤ 3*k.minFac+2 := by
  classical
  let U := H.filter (fun a => a+k ∈ H ∨ a+(k-1) ∈ H)
  let E := (Finset.range (k-3)).filter (fun t => 1 < (H ∩ block k t).card)
  let q := k.minFac
  have hq : 2 ≤ q := (Nat.minFac_prime (show k ≠ 1 by omega)).two_le
  have nonempty (t : ℕ) (ht : t<k-3) : (H ∩ block k t).Nonempty := by
    have hend := Nat.mul_le_mul_right k (show t+1 ≤ k-3 by omega)
    rw [Nat.succ_mul] at hend
    obtain ⟨i,hi,hx⟩ := HH (t*k+1) 1 (by omega) (by omega) (by omega)
    refine ⟨t*k+1+i*1, Finset.mem_inter.mpr ⟨hx, Finset.mem_Ico.mpr ?_⟩⟩
    rw [Nat.succ_mul]
    omega
  have hE : E.card ≤ 2 := heavy_block_count (by omega) H hcard nonempty
  let bad := badStarts (k-3) q E
  let G := Finset.range (k-3) \ bad
  have hbad : bad.card ≤ 3*q := card_badStarts_le_three _ _ _ hE
  have hbsub : bad ⊆ Finset.range (k-3) := Finset.filter_subset _ _
  have hgc : G.card + bad.card = k-3 := by
    simpa [G] using Finset.card_sdiff_add_card_eq_card hbsub
  let f (t : ℕ) : ℕ := if ht : t<k-3 then (nonempty t ht).choose else 0
  have hpoint (t : ℕ) (ht : t<k-3) : f t ∈ H ∩ block k t := by
    simpa [f, ht] using (nonempty t ht).choose_spec
  have gt (t : ℕ) (ht : t∈G) := Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1
  have hmap : Set.MapsTo f (↑G : Set ℕ) (↑(H \ U) : Set ℕ) := by
    intro t ht
    have ht' := gt t ht
    have hnot : ¬(k-3 < t+q ∨ ∃ e ∈ E, t ≤ e ∧ e < t+q) :=
      fun hn => (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht',hn⟩)
    have hwindow : t+q ≤ k-3 := by omega
    have hc (j : ℕ) (hj : j<q) : (H ∩ block k (t+j)).card=1 := by
      have hcut : t+j<k-3 := by omega
      have := Finset.card_pos.mpr (nonempty _ hcut)
      by_contra! hn
      apply hnot
      right
      exact ⟨t+j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcut,by omega⟩, by omega, by omega⟩
    have hfin (d : ℕ) (hd : d≤q) : (t+d)*k ≤ N :=
      (Nat.mul_le_mul_right k (by omega)).trans hN
    have hx := hpoint t ht'
    apply Finset.mem_sdiff.mpr
    refine ⟨(Finset.mem_inter.mp hx).1, ?_⟩
    intro hU
    obtain h | h := (Finset.mem_filter.mp hU).2
    · exact forbid_jump (by omega) hq (hfin q le_rfl) HH hc hx (by omega) le_rfl (Nat.minFac_dvd k) h
    · exact forbid_jump (by omega) le_rfl (hfin 2 hq) HH (fun j hj => hc j (by omega)) hx
        (by omega) (by omega) (by omega : 2 ∣ k-1) h
  have hcount : G.card ≤ (H \ U).card := by
    apply Finset.card_le_card_of_injOn f hmap
    intro t ht u hu heq
    have hx := (Finset.mem_inter.mp (hpoint t (gt t ht))).2
    have hy := (Finset.mem_inter.mp (hpoint u (gt u hu))).2
    exact different_blocks hx (heq.symm ▸ hy)
  have split := Finset.card_sdiff_add_card_eq_card (show U ⊆ H from Finset.filter_subset _ _)
  change U.card ≤ 3*q+2
  omega

theorem large_gap_count {k N : ℕ} (hk : 5 ≤ k) (ho : k%2=1) (hN : (k-3)*k ≤ N)
    (B : Finset ℕ) (hb : B ⊆ Finset.Icc 1 N) (hc : B.card=k-1) (HH : Hits k N B) :
    ((Finset.range (k-2)).filter (fun i => k-2 < gap B i)).card ≤ 3*k.minFac+2 := by
  classical
  apply le_trans ?_ (long_start_count hk ho hN B hc HH)
  apply Finset.card_le_card_of_injOn (point B)
  · intro i hi
    obtain ⟨hr, hg⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hr
    have hnext : i+1<B.card := by omega
    have hle := gap_le_of_hits (by omega : 2≤k) hb HH hnext
    have hstrict := point_strict (B:=B) (Nat.lt_succ_self i) hnext
    have hmem := point_mem (B:=B) (i:=i+1) hnext
    refine Finset.mem_filter.mpr ⟨point_mem (by omega : i < B.card),?_⟩
    unfold gap at hle hg
    rcases (by omega : point B (i+1)=point B i+k ∨ point B (i+1)=point B i+(k-1)) with h | h
    · exact Or.inl (h ▸ hmem)
    · exact Or.inr (h ▸ hmem)
  · intro i hi j hj heq
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (point_strict (B:=B) hij (by omega)).ne heq
    · exact (point_strict (B:=B) hji (by omega)).ne heq.symm


end E142Sublinear

namespace E142Sublinear

private theorem gapDeficit_telescopes {k N : ℕ} {B : Finset ℕ} (hk : 2 ≤ k)
    (hb : B ⊆ Finset.Icc 1 N) (hh : Hits k N B) (n : ℕ) (hn : n < B.card) :
    (∑ i ∈ Finset.range n, (k - gap B i)) + point B n = n * k + point B 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (by omega)
    have hle := gap_le_of_hits hk hb hh hn
    have hlt := point_strict (B := B) (Nat.lt_succ_self n) hn
    have hgap : gap B n + point B n = point B (n + 1) := Nat.sub_add_cancel hlt.le
    have hdef : (k - gap B n) + gap B n = k := Nat.sub_add_cancel hle
    rw [Finset.sum_range_succ, Nat.succ_mul]
    change (∑ i ∈ Finset.range n, (k - gap B i)) + (k - gap B n) +
      point B (n + 1) = n * k + k + point B 0
    omega

/-- The interior deficits consume at most the total deficit of the padded gaps
from 0 through the sorted holes to N+1. -/
theorem gapDeficit_budget_add {k N : ℕ} {B : Finset ℕ} (hk : 5 ≤ k)
    (hb : B ⊆ Finset.Icc 1 N) (hcard : B.card = k - 1) (hh : Hits k N B)
    (hkN : k ≤ N) :
    (∑ i ∈ Finset.range (k - 2), (k - gap B i)) + N + 1 ≤ k * k := by
  have hfirst : point B 0 ≤ k := by
    obtain ⟨j, hj, hbj⟩ := hh 1 1 (by omega) (by omega) (by omega)
    obtain ⟨t, ht, heq⟩ := exists_index hbj
    by_cases hzero : t = 0
    · subst t
      omega
    · have := point_strict (B := B) (show 0 < t by omega) ht
      omega
  have hlast : N + 1 ≤ point B (k - 2) + k := by
    obtain ⟨j, hj, hbj⟩ := hh (N - k + 1) 1 (by omega) (by omega) (by omega)
    obtain ⟨t, ht, heq⟩ := exists_index hbj
    by_cases he : t = k - 2
    · rw [he] at heq
      omega
    · have := point_strict (B := B) (show t < k - 2 by omega) (by omega)
      omega
  have hsum := gapDeficit_telescopes (by omega : 2 ≤ k) hb hh (k - 2) (by omega)
  have hprod : (k - 2) * k + 2 * k = k * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

theorem gapDeficit_budget {k N : ℕ} {B : Finset ℕ} (hk : 5 ≤ k)
    (hb : B ⊆ Finset.Icc 1 N) (hcard : B.card = k - 1) (hh : Hits k N B)
    (hN : (k - 3) * k ≤ N) :
    (∑ i ∈ Finset.range (k - 2), (k - gap B i)) ≤ 3 * k := by
  have hkN : k ≤ N := by
    have hle := Nat.mul_le_mul_right k (show 1 ≤ k - 3 by omega)
    simpa using hle.trans hN
  have hbudget := gapDeficit_budget_add hk hb hcard hh hkN
  have hprod : (k - 3) * k + 3 * k = k * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

end E142Sublinear

namespace E142Sublinear

/-- A repetition at the next position and a new value cannot both occur there. -/
theorem adjacentRepeats_add_image_card_le {α : Type*} [DecidableEq α]
    (f : ℕ → α) (n : ℕ) :
    ((Finset.range (n - 1)).filter (fun i => f i = f (i + 1))).card +
      ((Finset.range n).image f).card ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      let S := (Finset.range k).filter (fun i => f i = f (i + 1))
      let T := (Finset.range (k + 1)).image f
      have ih' : S.card + T.card ≤ k + 1 := ih
      have hstep : (Finset.range (k + 1)).filter (fun i => f i = f (i + 1)) =
          if f k = f (k + 1) then insert k S else S := by
        rw [Finset.range_add_one, Finset.filter_insert]
      change ((Finset.range (k + 1)).filter (fun i => f i = f (i + 1))).card +
        ((Finset.range ((k + 1) + 1)).image f).card ≤ (k + 1) + 1
      rw [hstep, Finset.range_add_one (n := k + 1), Finset.image_insert]
      change (if f k = f (k + 1) then insert k S else S).card +
        (insert (f (k + 1)) T).card ≤ (k + 1) + 1
      by_cases heq : f k = f (k + 1)
      · have hv : f (k + 1) ∈ T := heq ▸
          Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_self k))
        rw [if_pos heq, Finset.insert_eq_of_mem hv]
        have hcard := Finset.card_insert_le k S
        omega
      · rw [if_neg heq]
        have hcard := Finset.card_insert_le (f (k + 1)) T
        omega

end E142Sublinear

namespace E142Sublinear

/-- If the first `t` positive residue classes of step `d` each contain a
mark, at least `t` of the `n` marks have distinct residues. A gap of exactly
`d` joins equal residues, and each such repetition uses another mark. -/
theorem residue_gap_bound {n d t : ℕ} (a : ℕ → ℕ) (hd : 0 < d) (ht : t ≤ d)
    (covered : ∀ r < t, ∃ i < n, ∃ j : ℕ, a i = r+1+j*d) :
    ((Finset.range (n-1)).filter (fun i => a (i+1)-a i = d)).card + t ≤ n := by
  let f (i : ℕ) := (a i + (d-1)) % d
  have residues : Finset.range t ⊆ (Finset.range n).image f := by
    intro r hr
    have hlt := Finset.mem_range.mp hr
    obtain ⟨i,hi,j,hj⟩ := covered r hlt
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    dsimp [f]
    rw [hj, show r+1+j*d+(d-1) = r+(j+1)*d by rw [Nat.succ_mul j d]; omega]
    simp [Nat.mod_eq_of_lt (hlt.trans_le ht)]
  have extra : (Finset.range (n-1)).filter (fun i => a (i+1)-a i = d) ⊆
      (Finset.range (n-1)).filter (fun i => f i = f (i+1)) := by
    intro i hi
    obtain ⟨hir, he⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hir, ?_⟩
    have hs : a (i+1) = a i + d := by omega
    dsimp [f]
    rw [hs, show a i+d+(d-1) = (a i+(d-1))+d by omega, Nat.add_mod_right]
  have hr : t ≤ ((Finset.range n).image f).card := by
    simpa using Finset.card_mono residues
  have hrep := adjacentRepeats_add_image_card_le f n
  exact (Nat.add_le_add (Finset.card_mono extra) hr).trans hrep

end E142Sublinear

namespace E142Sublinear

/-- Progressions starting at `1,…,t` and having step `d` account for `t`
distinct residue classes. This bounds how often two consecutive holes can differ by `d`. -/
theorem hits_gap_capacity {k N d t : ℕ} {B : Finset ℕ} (hd : 0 < d) (ht : t ≤ d)
    (hfit : t+(k-1)*d ≤ N) (H : Hits k N B) :
    ((Finset.range (B.card-1)).filter (fun i => gap B i=d)).card + t ≤ B.card := by
  apply residue_gap_bound (point B) hd ht
  intro r hr
  obtain ⟨j, _, hmem⟩ := H (r+1) d (by omega) hd (by omega)
  obtain ⟨i,hi,he⟩ := exists_index hmem
  exact ⟨i,hi,j,he⟩

theorem offset_capacity {k N s : ℕ} {B : Finset ℕ} (hk : 5 ≤ k) (hs : 3 ≤ s) (hsk : s < k)
    (hN : (k-3)*k ≤ N) (hcard : B.card=k-1) (H : Hits k N B) :
    ((Finset.range (k-2)).filter (fun i => gap B i=k-s)).card ≤ s-1 := by
  have fit : (k-s)+(k-1)*(k-s) ≤ N := by
    calc (k-s)+(k-1)*(k-s) = k*(k-s) := by
          rw [show k-s+(k-1)*(k-s) = ((k-1)+1)*(k-s) by ring, show k-1+1=k by omega]
         _ = (k-s)*k := Nat.mul_comm _ _
         _ ≤ (k-3)*k := Nat.mul_le_mul_right k (by omega)
         _ ≤ N := hN
  have hc := hits_gap_capacity (by omega : 0 < k-s) (le_refl (k-s)) fit H
  rw [hcard, show k-1-1=k-2 by omega] at hc
  omega

/-- At step `k-2`, exactly the first `x` classes have an available first progression
at length `(k-3)*k+x+2`. -/
theorem main_step_capacity {k N x : ℕ} {B : Finset ℕ} (hk : 5 ≤ k) (hx : x ≤ k-2)
    (hN : (k-3)*k+x+2 ≤ N) (hcard : B.card=k-1) (H : Hits k N B) :
    ((Finset.range (k-2)).filter (fun i => gap B i=k-2)).card + x ≤ k-1 := by
  let z := k-3
  have he : (k-1)*(k-2) = (k-3)*k+2 := by
    calc (k-1)*(k-2) = (z+2)*(z+1) := by dsimp [z]; congr 1 <;> omega
         _ = z*(z+3)+2 := by ring
         _ = (k-3)*k+2 := by rw [show z+3=k by dsimp [z]; omega]
  have hc := hits_gap_capacity (by omega : 0 < k-2) hx (by omega : x+(k-1)*(k-2) ≤ N) H
  rwa [hcard, show k-1-1=k-2 by omega] at hc

end E142Sublinear

namespace E142Sublinear

/-- Gaps of each intermediate deficit contribute at most `s-1` indices; all gaps
    whose deficit exceeds `u` consume at least `u+1` each from the total budget. -/
theorem deficit_count_bound {k u x L D : ℕ} (g : ℕ → ℕ) (hk : 5 ≤ k)
    (hu : 3 ≤ u) (_huk : u < k-1) (hg : ∀ i ∈ Finset.range (k-2), g i ≤ k)
    (hL : ((Finset.range (k-2)).filter (fun i => k-2 < g i)).card ≤ L)
    (hx : ((Finset.range (k-2)).filter (fun i => g i = k-2)).card + x ≤ k-1)
    (hm : ∀ s : ℕ, 3 ≤ s → s ≤ u →
      ((Finset.range (k-2)).filter (fun i => g i = k-s)).card ≤ s-1)
    (hD : ∑ i ∈ Finset.range (k-2), (k-g i) ≤ D) :
    x ≤ 1+L+u*(u-1)/2+D/(u+1) := by
  let I := Finset.range (k-2)
  let high := I.filter (fun i => k-2 < g i)
  let eq := I.filter (fun i => g i = k-2)
  let mid := I.filter (fun i => 3 ≤ k-g i ∧ k-g i ≤ u)
  let far := I.filter (fun i => u < k-g i)
  have cover : I ⊆ high ∪ eq ∪ mid ∪ far := by
    intro i hi
    simp only [Finset.mem_union, high, eq, mid, far, Finset.mem_filter, hi, true_and]
    omega
  have hsize : k-2 ≤ high.card + eq.card + mid.card + far.card := by
    have c := Finset.card_le_card cover
    have a := Finset.card_union_le (high ∪ eq ∪ mid) far
    have b := Finset.card_union_le (high ∪ eq) mid
    have e := Finset.card_union_le high eq
    have hI : I.card = k-2 := Finset.card_range _
    omega
  have hmid : mid.card ≤ u*(u-1)/2 := calc
    mid.card = ∑ s ∈ Finset.range u, (mid.filter (fun i => k-g i-1 = s)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro i hi
      obtain ⟨_,lo,up⟩ := Finset.mem_filter.mp hi
      change k-g i-1 ∈ Finset.range u
      exact Finset.mem_range.mpr (by omega)
    _ ≤ ∑ s ∈ Finset.range u, s := by
      apply Finset.sum_le_sum
      intro s hs
      have hsu := Finset.mem_range.mp hs
      by_cases hsmall : s < 2
      · have hempty : mid.filter (fun i => k-g i-1 = s) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨him,he⟩ := Finset.mem_filter.mp hi
          obtain ⟨_,hlo,hup⟩ := Finset.mem_filter.mp him
          omega
        simp [hempty]
      · have hsub : mid.filter (fun i => k-g i-1 = s) ⊆ I.filter (fun i => g i = k-(s+1)) := by
          intro i hi
          obtain ⟨him,he⟩ := Finset.mem_filter.mp hi
          obtain ⟨hiI,lo,up⟩ := Finset.mem_filter.mp him
          have hgi := hg i hiI
          exact Finset.mem_filter.mpr ⟨hiI, by omega⟩
        exact (Finset.card_le_card hsub).trans (by simpa using hm (s+1) (by omega) (by omega))
    _ = _ := Finset.sum_range_id _
  have hfar : far.card ≤ D/(u+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos u)).mpr
    calc
      far.card*(u+1) = ∑ _i ∈ far, (u+1) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ i ∈ far, (k-g i) := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ I, (k-g i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ D := hD
  change high.card ≤ L at hL
  change eq.card+x ≤ k-1 at hx
  omega

end E142Sublinear

namespace E142Sublinear

/-- With a bound `L` on gaps of size `k-1` or `k`, the remaining gaps give an
explicit bound on the excess beyond `(k-3)*k+2`. -/
theorem cover_offset_bound_of_large_gaps {k N x u L : ℕ} {B : Finset ℕ} (hk : 5 ≤ k)
    (hx : x ≤ k-2) (hu : 3 ≤ u) (huk : u < k-1) (hN : (k-3)*k+x+2 ≤ N)
    (hB : B ⊆ Finset.Icc 1 N) (hcard : B.card=k-1) (H : Hits k N B)
    (hlarge : ((Finset.range (k-2)).filter (fun i => k-2 < gap B i)).card ≤ L) :
    x ≤ 1 + L + u*(u-1)/2 + 3*k/(u+1) := by
  have hlo : (k-3)*k ≤ N := by omega
  apply deficit_count_bound (gap B) hk hu huk _ hlarge (main_step_capacity hk hx hN hcard H) _
    (gapDeficit_budget hk hB hcard H hlo)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact gap_le_of_hits (by omega) hB H (by omega)
  · intro s hs hsu
    exact offset_capacity hk hs (by omega) hlo hcard H

end E142Sublinear

namespace E142Sublinear

/-- Holes in the `d` consecutive blocks beginning after the first `t` blocks. -/
def W (B : Finset ℕ) (k t d : ℕ) : Finset ℕ :=
  B.filter (fun x => t*k < x ∧ x ≤ (t+d)*k)

theorem window_residue_card {B : Finset ℕ} {k N t d : ℕ} (hk : 0 < k)
    (hc : Hits k N B) (hend : (t+d)*k ≤ N) :
    d ≤ ((W B k t d).image (fun x => x % d)).card := by
  by_cases hd : d = 0
  · simp [hd]
  let s := t*k+1
  have bound : (t+d)*k = t*k+k*d := by ring
  have hsplit : (k-1)*d+d = k*d := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega]
  have hinj : Set.InjOn (fun j : ℕ => (s+j)%d) (↑(Finset.range d) : Set ℕ) := by
    intro x hx y hy heq
    have he : x%d = y%d := Nat.ModEq.add_left_cancel' s heq
    simpa [Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] using he
  have hsub : (Finset.range d).image (fun j => (s+j)%d) ⊆
      (W B k t d).image (fun x => x%d) := by
    intro r hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    have hj' := Finset.mem_range.mp hj
    obtain ⟨i,hi,hm⟩ := hc (s+j) d (by dsimp [s]; omega) (by omega)
      (by dsimp [s]; omega)
    refine Finset.mem_image.mpr ⟨s+j+i*d, Finset.mem_filter.mpr ⟨hm, ?_⟩, by simp⟩
    have hmult := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    dsimp [s]
    omega
  have hcard := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injOn hinj, Finset.card_range] using hcard

private theorem window_card_add (B : Finset ℕ) (k t a b : ℕ) :
    (W B k t (a+b)).card = (W B k t a).card + (W B k (t+a) b).card := by
  have hlow : t*k ≤ (t+a)*k := Nat.mul_le_mul_right k (by omega)
  have hhigh : (t+a)*k ≤ (t+a+b)*k := Nat.mul_le_mul_right k (by omega)
  have heq : W B k t (a+b) = W B k t a ∪ W B k (t+a) b := by
    ext x
    by_cases hx : x ∈ B
    · simp only [W, Finset.mem_filter, Finset.mem_union, hx, true_and, ← Nat.add_assoc]
      by_cases hmid : x ≤ (t+a)*k <;> omega
    · simp [W, hx]
  have hdisj : Disjoint (W B k t a) (W B k (t+a) b) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Nat.not_lt_of_ge (Finset.mem_filter.mp h1).2.2) (Finset.mem_filter.mp h2).2.1
  rw [heq, Finset.card_union_of_disjoint hdisj]

theorem window_occupancy {B : Finset ℕ} {k N L t d : ℕ} (hk : 0 < k)
    (hN : L*k ≤ N) (hB : B.card ≤ L+2) (hc : Hits k N B) (ht : t+d ≤ L) :
    (W B k t d).card ≤ d+2 ∧ d ≤ ((W B k t d).image (fun x => x%d)).card := by
  have lower (u e : ℕ) (hu : u+e ≤ L) : e ≤ (W B k u e).card :=
    (window_residue_card hk hc ((Nat.mul_le_mul_right k hu).trans hN)).trans Finset.card_image_le
  refine ⟨?_, window_residue_card hk hc ((Nat.mul_le_mul_right k ht).trans hN)⟩
  let e := L-(t+d)
  have he : t+d+e = L := by dsimp [e]; omega
  have hleft := lower 0 t (by omega)
  have hright := lower (t+d) e (by omega)
  have hsum : (W B k 0 (t+d+e)).card ≤ L+2 :=
    (Finset.card_le_card (Finset.filter_subset _ B)).trans hB
  rw [window_card_add B k 0 (t+d) e, window_card_add B k 0 t d] at hsum
  simp only [Nat.zero_add] at hsum
  omega

theorem tail_occupancy {B : Finset ℕ} {k N L : ℕ} (hk : 0 < k)
    (hN : L*k ≤ N) (hB : B.card ≤ L+2) (hc : Hits k N B) :
    (B.filter (fun x => L*k<x)).card ≤ 2 := by
  let U := W B k 0 L
  let T := B.filter (fun x => L*k<x)
  have hlo : L ≤ U.card := (window_residue_card (t := 0) (d := L) hk hc
    (by simpa only [Nat.zero_add] using hN)).trans Finset.card_image_le
  have hd : Disjoint U T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2.2
    have h2 := (Finset.mem_filter.mp hy).2
    simpa only [Nat.zero_add] using (Nat.not_lt_of_ge h1) (by simpa only [Nat.zero_add] using h2)
  have hs : U ∪ T ⊆ B := Finset.union_subset (Finset.filter_subset _ B) (Finset.filter_subset _ B)
  have hn := (Finset.card_le_card hs).trans hB
  rw [Finset.card_union_of_disjoint hd] at hn
  change T.card ≤ 2
  omega

end E142Sublinear

namespace E142Sublinear

/-- When the positive step is a multiple of the modulus, the largest member
of each occupied residue class starts no pair at that distance. -/
theorem pair_multiple_card_add_residue_card_le (H : Finset ℕ) {q l : ℕ}
    (hl : 0 < l) (hq : q ∣ l) :
    (H.filter (fun x => x + l ∈ H)).card + (H.image (fun x => x % q)).card ≤ H.card := by
  let terminals := H.filter (fun x => x + l ∉ H)
  have hsub : H.image (fun x => x % q) ⊆ terminals.image (fun x => x % q) := by
    intro r hr
    obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp hr
    let fiber := H.filter (fun a => a % q = r)
    have hne : fiber.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hxr⟩⟩
    let last := fiber.max' hne
    have hlast : last ∈ fiber := fiber.max'_mem hne
    obtain ⟨hmem, hmod⟩ := Finset.mem_filter.mp hlast
    refine Finset.mem_image.mpr ⟨last, Finset.mem_filter.mpr ⟨hmem, ?_⟩, hmod⟩
    intro hnext
    have hnext' : last + l ∈ fiber := by
      refine Finset.mem_filter.mpr ⟨hnext, ?_⟩
      rwa [Nat.add_mod, Nat.mod_eq_zero_of_dvd hq, Nat.add_zero, Nat.mod_mod]
    have hmax : last + l ≤ last := fiber.le_max' _ hnext'
    omega
  have hle : (H.image (fun x => x % q)).card ≤ terminals.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  calc
    _ ≤ (H.filter (fun x => x + l ∈ H)).card + terminals.card := Nat.add_le_add_left hle _
    _ = H.card := H.card_filter_add_card_filter_not (fun x => x + l ∈ H)

theorem pair_card_add_residue_card_le (H : Finset ℕ) {d : ℕ} (hd : 0 < d) :
    (H.filter (fun x => x + d ∈ H)).card + (H.image (fun x => x % d)).card ≤ H.card :=
  pair_multiple_card_add_residue_card_le H hd (Nat.dvd_refl d)

theorem pair_card_le_two (H : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hres : ∀ r < d, ∃ x ∈ H, x % d = r) (hH : H.card ≤ d + 2) :
    (H.filter (fun x => x + d ∈ H)).card ≤ 2 := by
  have hsub : Finset.range d ⊆ H.image (fun x => x % d) := by
    intro r hr
    exact Finset.mem_image.mpr (hres r (Finset.mem_range.mp hr))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hcount := pair_card_add_residue_card_le H hd
  omega

end E142Sublinear

namespace E142Sublinear

/-- Gaps of each intermediate deficit contribute at most `M` indices; all gaps
    whose deficit exceeds `u` consume at least `u+1` each from the total budget. -/
theorem deficit_count_bound_linear {k u x L D M : ℕ} (g : ℕ → ℕ) (hk : 5 ≤ k)
    (hu : 3 ≤ u) (_huk : u < k-1) (hg : ∀ i ∈ Finset.range (k-2), g i ≤ k)
    (hL : ((Finset.range (k-2)).filter (fun i => k-2 < g i)).card ≤ L)
    (hx : ((Finset.range (k-2)).filter (fun i => g i = k-2)).card + x ≤ k-1)
    (hm : ∀ s : ℕ, 3 ≤ s → s ≤ u →
      ((Finset.range (k-2)).filter (fun i => g i = k-s)).card ≤ M)
    (hD : ∑ i ∈ Finset.range (k-2), (k-g i) ≤ D) :
    x ≤ 1+L+M*u+D/(u+1) := by
  let I := Finset.range (k-2)
  let high := I.filter (fun i => k-2 < g i)
  let eq := I.filter (fun i => g i = k-2)
  let mid := I.filter (fun i => 3 ≤ k-g i ∧ k-g i ≤ u)
  let far := I.filter (fun i => u < k-g i)
  have cover : I ⊆ high ∪ eq ∪ mid ∪ far := by
    intro i hi
    simp only [Finset.mem_union, high, eq, mid, far, Finset.mem_filter, hi, true_and]
    omega
  have hsize : k-2 ≤ high.card + eq.card + mid.card + far.card := by
    have c := Finset.card_le_card cover
    have a := Finset.card_union_le (high ∪ eq ∪ mid) far
    have b := Finset.card_union_le (high ∪ eq) mid
    have e := Finset.card_union_le high eq
    have hI : I.card = k-2 := Finset.card_range _
    omega
  have hmid : mid.card ≤ M*u := calc
    mid.card = ∑ s ∈ Finset.Icc 3 u, (mid.filter (fun i => k-g i = s)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro i hi
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2
    _ ≤ ∑ _s ∈ Finset.Icc 3 u, M := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hslo,hsup⟩ := Finset.mem_Icc.mp hs
      have hsub : mid.filter (fun i => k-g i=s) ⊆ I.filter (fun i => g i=k-s) := by
        intro i hi
        obtain ⟨him, he⟩ := Finset.mem_filter.mp hi
        obtain ⟨hiI,_,_⟩ := Finset.mem_filter.mp him
        have hgi := hg i hiI
        exact Finset.mem_filter.mpr ⟨hiI, by omega⟩
      exact (Finset.card_le_card hsub).trans (hm s hslo hsup)
    _ ≤ M*u := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.card_Icc, Nat.mul_comm]
      exact Nat.mul_le_mul_left M (by omega)
  have hfar : far.card ≤ D/(u+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos u)).mpr
    calc
      far.card*(u+1) = ∑ _i ∈ far, (u+1) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ i ∈ far, (k-g i) := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ I, (k-g i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ D := hD
  change high.card ≤ L at hL
  change eq.card+x ≤ k-1 at hx
  omega

end E142Sublinear

namespace E142Sublinear

/-- The first and last windows of `d` complete blocks each admit at most two
pairs at distance `d`. Their overlap has length at least `k`, so every such pair
outside those windows has its second point in the tail, which contains at most two holes. -/
theorem two_window_pair_capacity {B : Finset ℕ} {k N L d : ℕ}
    (hk : 0 < k) (hd : 0 < d) (hdL : d ≤ L) (hdk : d ≤ k) (hov : L+1 ≤ 2*d)
    (hN : L*k ≤ N) (hsub : B ⊆ Finset.Icc 1 N) (hcard : B.card ≤ L+2)
    (H : Hits k N B) : (B.filter (fun x => x+d ∈ B)).card ≤ 6 := by
  let U := W B k 0 d
  let V := W B k (L-d) d
  let pairs (S : Finset ℕ) := S.filter (fun x => x+d ∈ S)
  let late := (pairs B).filter (fun x => L*k < x+d)
  have bound (t : ℕ) (ht : t+d ≤ L) : (pairs (W B k t d)).card ≤ 2 := by
    obtain ⟨hsize,hres⟩ := window_occupancy hk hN hcard H ht
    have hc := pair_card_add_residue_card_le (W B k t d) hd
    dsimp [pairs]
    omega
  have hU : (pairs U).card ≤ 2 := bound 0 (by omega)
  have hV : (pairs V).card ≤ 2 := bound (L-d) (by omega)
  have htail : late.card ≤ 2 := by
    apply le_trans ?_ (tail_occupancy hk hN hcard H)
    apply Finset.card_le_card_of_injOn (fun x => x+d)
    · intro x hx
      obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2,ht⟩
    · intro x _ y _ he
      exact Nat.add_right_cancel he
  have overlap := Nat.mul_le_mul_right k (show L-d+1 ≤ d by omega)
  rw [Nat.succ_mul] at overlap
  have cover : pairs B ⊆ pairs U ∪ pairs V ∪ late := by
    intro x hx
    obtain ⟨hxB,hxdB⟩ := Finset.mem_filter.mp hx
    by_cases hlate : L*k < x+d
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hlate⟩)
    apply Finset.mem_union_left
    by_cases hleft : x+d ≤ d*k
    · apply Finset.mem_union_left
      have hxpos := (Finset.mem_Icc.mp (hsub hxB)).1
      have inU (z : ℕ) (hz : z ∈ B) (hp : 0 < z) (hu : z ≤ d*k) : z ∈ U := by
        exact Finset.mem_filter.mpr ⟨hz, by simpa using And.intro hp hu⟩
      exact Finset.mem_filter.mpr ⟨inU x hxB hxpos (by omega), inU (x+d) hxdB (by omega) hleft⟩
    · apply Finset.mem_union_right
      have inV (z : ℕ) (hz : z ∈ B) (hl : (L-d)*k < z) (hu : z ≤ L*k) : z ∈ V := by
        exact Finset.mem_filter.mpr ⟨hz, hl, by simpa [Nat.sub_add_cancel hdL] using hu⟩
      exact Finset.mem_filter.mpr ⟨inV x hxB (by omega) (by omega), inV (x+d) hxdB (by omega) (by omega)⟩
  have hc := (Finset.card_mono cover).trans (Finset.card_union_le _ _)
  have hu := Finset.card_union_le (pairs U) (pairs V)
  change (pairs B).card ≤ 6
  omega

/-- Consecutive gaps inject into all pairs at the same positive distance. -/
theorem gap_card_le_pair_card (B : Finset ℕ) {d : ℕ} (hd : 0 < d) :
    ((Finset.range (B.card-1)).filter (fun i => gap B i=d)).card ≤
      (B.filter (fun x => x+d ∈ B)).card := by
  apply Finset.card_le_card_of_injOn (point B)
  · intro i hi
    obtain ⟨hir,he⟩ := Finset.mem_filter.mp hi
    have hir' := Finset.mem_range.mp hir
    have hn := point_mem (B:=B) (i:=i+1) (by omega)
    unfold gap at he
    exact Finset.mem_filter.mpr ⟨point_mem (by omega), (show point B (i+1)=point B i+d by omega) ▸ hn⟩
  · intro i hi j hj he
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact (point_strict (B:=B) h (by omega)).ne he
    · exact (point_strict (B:=B) h (by omega)).ne he.symm

/-- Uniform near-`k` gap capacities give a linear middle term in the excess bound. -/
theorem square_cover_offset_bound {k N x u L : ℕ} {B : Finset ℕ} (hk : 5 ≤ k)
    (hx : x ≤ k-2) (hu : 3 ≤ u) (hut : 2*u ≤ k-3) (hN : (k-3)*k+x+2 ≤ N)
    (hB : B ⊆ Finset.Icc 1 N) (hcard : B.card=k-1) (H : Hits k N B)
    (hlarge : ((Finset.range (k-2)).filter (fun i => k-2 < gap B i)).card ≤ L) :
    x ≤ 1+L+6*u+3*k/(u+1) := by
  have hlo : (k-3)*k ≤ N := by omega
  apply deficit_count_bound_linear (gap B) hk hu (by omega) _ hlarge (main_step_capacity hk hx hN hcard H) _
    (gapDeficit_budget hk hB hcard H hlo)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact gap_le_of_hits (by omega) hB H (by omega)
  · intro s hs hsu
    have hstep : 0 < k-s := by omega
    have hcount := (gap_card_le_pair_card B hstep).trans
      (two_window_pair_capacity (by omega : 0 < k) hstep (by omega : k-s ≤ k-3) (by omega)
        (by omega) hlo hB (by omega) H)
    rwa [hcard, show k-1-1=k-2 by omega] at hcount

end E142Sublinear

namespace E142Sublinear

theorem square_bucket_bound_coeff {t k q C x : ℕ} (ht : t = Nat.sqrt k) (hq : q*q ≤ k)
    (hx : x ≤ C*q+C+6*t+3*k/(t+1)) : x ≤ (C+9)*t+(C+2) := by
  have hqt : q ≤ t := ht ▸ Nat.le_sqrt.mpr hq
  have hs : k < (t+1)*(t+1) := ht ▸ Nat.lt_succ_sqrt k
  have hd : 3*k/(t+1) < 3*(t+1) := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left hs (by decide : 0 < 3)
  have hC := Nat.mul_le_mul_left C hqt
  rw [Nat.add_mul]
  omega

theorem square_bucket_bound {t k q x : ℕ} (ht : t = Nat.sqrt k) (hq : q*q ≤ k)
    (hx : x ≤ 3*q+3+6*t+3*k/(t+1)) : x ≤ 12*t+5 :=
  square_bucket_bound_coeff (C := 3) ht hq hx

end E142Sublinear


namespace E142Sublinear

open Filter Asymptotics

/-- The integer square root is bounded by the real one-half power. -/
theorem sqrt_natCast_le_rpow (k : ℕ) :
    (Nat.sqrt k : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.nat_sqrt_le_real_sqrt

/-- The one-half power on natural inputs grows sublinearly. -/
theorem sqrt_rpow_isLittleO_id :
    (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply isLittleO_of_tendsto (fun n hn => by simp [hn])
  refine ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr (fun n => ?_)
  dsimp
  rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num,
    Real.rpow_sub_one' (Nat.cast_nonneg n) (by norm_num : (1 / 2 : ℝ) - 1 ≠ 0)]

end E142Sublinear


namespace E142Sublinear

open Filter Asymptotics

/-- Bound for the offset of a cover under the six-per-deficit estimate. -/
def sqrtEnvelope (k : ℕ) : ℕ := 12 * Nat.sqrt k + 5

/-- The floor square root is an available trial size and the next offset
after the integer bound still belongs to the strip. -/
theorem sqrt_trial_and_endpoint {k : ℕ} (hk : 169 ≤ k) :
    3 ≤ Nat.sqrt k ∧ Nat.sqrt k ≤ (k-3)/2 ∧ sqrtEnvelope k + 1 ≤ k-2 := by
  let t := Nat.sqrt k
  have ht : 13 ≤ t := Nat.le_sqrt.mpr (by omega)
  have hsq : t*t ≤ k := Nat.sqrt_le k
  have hmul := Nat.mul_le_mul_left t ht
  change 3 ≤ t ∧ t ≤ (k-3)/2 ∧ 12*t+5+1 ≤ k-2
  omega

theorem sqrt_endpoint_in_strip {k : ℕ} (hk : 169 ≤ k) : sqrtEnvelope k + 1 ≤ k-2 :=
  (sqrt_trial_and_endpoint hk).2.2

/-- Evaluate the necessary offset inequality at `u = ⌊√k⌋`. -/
theorem sqrt_bound_of_certificate {k x : ℕ} (hk : 169 ≤ k) (hnp : ¬k.Prime)
    (cert : ∀ u : ℕ, 3 ≤ u → u ≤ (k-3)/2 →
      x ≤ 3*k.minFac+3 + 6*u + 3*k/(u+1)) : x ≤ sqrtEnvelope k := by
  obtain ⟨hlo, hhi, _⟩ := sqrt_trial_and_endpoint hk
  have hq : k.minFac*k.minFac ≤ k := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < k) hnp
  exact square_bucket_bound rfl hq (cert _ hlo hhi)

/-- The first excluded offset lies in the range where the covering estimate
is assumed, for every composite `k ≥ 169`. -/
theorem no_cover_at_sqrt_endpoint {k : ℕ} (hk : 169 ≤ k) (hnp : ¬k.Prime)
    (cover : ℕ → Prop)
    (cert : ∀ x : ℕ, 1 ≤ x → x ≤ k-2 → cover x → ∀ u : ℕ, 3 ≤ u → u ≤ (k-3)/2 →
      x ≤ 3*k.minFac+3 + 6*u + 3*k/(u+1)) :
    ¬cover (sqrtEnvelope k + 1) := by
  intro hc
  have h := sqrt_bound_of_certificate hk hnp (cert _ (by omega) (sqrt_endpoint_in_strip hk) hc)
  omega

/-- In real units the first excluded offset is at most `13√k`. -/
theorem sqrt_endpoint_le_rpow {k : ℕ} (hk : 169 ≤ k) :
    ((sqrtEnvelope k+1 : ℕ):ℝ) ≤ 13*(k:ℝ)^(1/2:ℝ) := by
  have ht : 13 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
  have hnat : sqrtEnvelope k + 1 ≤ 13 * Nat.sqrt k := by unfold sqrtEnvelope; omega
  calc
    _ ≤ ((13 * Nat.sqrt k : ℕ):ℝ) := by exact_mod_cast hnat
    _ = 13 * (Nat.sqrt k:ℝ) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_natCast_le_rpow k) (by norm_num)

/-- The integer endpoint gives an `O(√k)` and hence an `o(k)` bound on
every filter of natural indices tending to infinity. -/
theorem sqrt_error_asymptotics {F : Filter ℕ} (hF : F ≤ atTop) (E : ℕ → ℕ)
    (he : ∀ᶠ k in F, E k ≤ sqrtEnvelope k + 1) :
    ((fun k : ℕ => (E k : ℝ)) =O[F] (fun k : ℕ => (k:ℝ)^(1/2:ℝ))) ∧
      ((fun k : ℕ => (E k : ℝ)) =o[F] (fun k : ℕ => (k:ℝ))) := by
  have hO : (fun k : ℕ => (E k : ℝ)) =O[F] (fun k : ℕ => (k:ℝ)^(1/2:ℝ)) := by
    apply isBigO_iff.mpr
    refine ⟨13, ?_⟩
    filter_upwards [he, hF (eventually_ge_atTop 169)] with k hbound hk
    have hle : (E k : ℝ) ≤ ((sqrtEnvelope k+1 : ℕ) : ℝ) := by exact_mod_cast hbound
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using
      hle.trans (sqrt_endpoint_le_rpow hk)
  exact ⟨hO, hO.trans_isLittleO (sqrt_rpow_isLittleO_id.mono hF)⟩

end E142Sublinear

namespace E142Mixed31

def holes (p : ℕ) : Finset ℕ :=
  insert (p*(p+1)+2) ((Finset.Icc 1 p).image (fun j => j*p+1))

lemma mem_holes_iff {p x : ℕ} :
    x ∈ holes p ↔ x = p*(p+1)+2 ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ p ∧ j*p+1 = x := by
  simp only [holes, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
  tauto

lemma multiple_succ_mem_holes {p j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p) :
    j*p+1 ∈ holes p := mem_holes_iff.mpr (Or.inr ⟨j, hj, hjp, rfl⟩)

lemma endpoint_mem_holes (p : ℕ) : p*(p+1)+2 ∈ holes p := mem_holes_iff.mpr (Or.inl rfl)

lemma holes_subset {p : ℕ} (_hp : 2 ≤ p) : holes p ⊆ Finset.Icc 1 (p*(p+1)+2) := by
  intro x hx
  rcases mem_holes_iff.mp hx with rfl | ⟨j, -, hj, rfl⟩
  · exact Finset.mem_Icc.mpr (by omega)
  · have := Nat.mul_le_mul_right p hj
    rw [Nat.mul_succ]
    exact Finset.mem_Icc.mpr (by omega)

lemma holes_card {p : ℕ} (hp : 2 ≤ p) : (holes p).card = p+1 := by
  have hpos : 0 < p := by omega
  have inj : Function.Injective (fun j : ℕ => j*p+1) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hpos (Nat.add_right_cancel hij)
  have he : p*(p+1)+2 ∉ (Finset.Icc 1 p).image (fun j => j*p+1) := by
    intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    have := Nat.mul_le_mul_right p (Finset.mem_Icc.mp hj).2
    rw [Nat.mul_succ] at he
    omega
  simp [holes, Finset.card_insert_of_notMem he, Finset.card_image_of_injective _ inj, Nat.card_Icc]


/-- A step coprime to the prime visits residue one in a full positive period. -/
theorem exists_one_mod {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hdp : d < p)
    (s : ℕ) : ∃ i : ℕ, 1 ≤ i ∧ i ≤ p ∧ (s+i*d)%p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hdn : (d : ZMod p) ≠ 0 := by
    intro hz
    have e := congrArg ZMod.val hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdp, ZMod.val_zero] at e
    omega
  let x : ZMod p := (1-s-d)/d
  refine ⟨x.val+1, by omega, by have := x.val_lt; omega, ?_⟩
  have e : ((s+(x.val+1)*d : ℕ) : ZMod p) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val, add_mul, one_mul]
    dsimp [x]
    rw [div_mul_cancel₀ _ hdn]
    ring
  simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt]
    using congrArg ZMod.val e


/-- The complement of a hitting set witnesses the extremal lower bound. -/
theorem lower_of_hitting {k N c : ℕ} (hk : 2 ≤ k) (H : Finset ℕ)
    (hH : H ⊆ Finset.Icc 1 N) (hc : H.card = c)
    (hit : ∀ s d : ℕ, 0 < s → 0 < d → s+(k-1)*d ≤ N → ∃ i < k, s+i*d ∈ H) :
    N-c ≤ Erdos142.r k N := by
  let S := Finset.Icc 1 N \ H
  have hsub : S ⊆ Finset.Icc 1 N := Finset.sdiff_subset
  have hsize : S.card = N-c := by
    simp [S, Finset.card_sdiff_of_subset hH, Nat.card_Icc, hc]
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro T hT hAP
    obtain ⟨s, d, hcard, hterms⟩ := hAP
    have hm (i : ℕ) (hi : i < k) : s+i*d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    by_cases hd : d = 0
    · have he : T = {s} := by
        apply Set.Subset.antisymm
        · rw [hterms, hd]
          rintro _ ⟨_, _, rfl⟩
          simp
        · exact Set.singleton_subset_iff.mpr (by simpa using hm 0 (by omega))
      simpa [he] using hcard.ge
    · have hb (i : ℕ) (hi : i < k) := Finset.mem_Icc.mp (hsub (hT (hm i hi)))
      have hs : 1 ≤ s := by simpa using (hb 0 (by omega)).1
      obtain ⟨i, hi, hh⟩ := hit s d (by omega)
        (by omega) (hb (k-1) (by omega)).2
      exact ((Finset.mem_sdiff.mp (hT (hm i hi))).2 hh).elim
  rw [← hsize]
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hsub, hfree, rfl⟩


/-- The reflected singleton colors hit every progression of length p+2. -/
theorem hits {p : ℕ} (hp : p.Prime) (s d : ℕ) (hs : 0 < s) (hd : 0 < d)
    (he : s+(p+2-1)*d ≤ p*(p+1)+2) : ∃ i < p+2, s+i*d ∈ holes p := by
  have hp2 := hp.two_le
  rw [show p+2-1=p+1 by omega] at he
  have hdp : d ≤ p := by
    by_contra! hn
    have := Nat.mul_le_mul_left (p+1) hn
    nlinarith
  rcases eq_or_lt_of_le hdp with rfl | hlt
  · rw [Nat.mul_comm (d+1) d] at he
    rcases (by omega : s=1 ∨ s=2) with rfl | rfl
    · refine ⟨1, by omega, ?_⟩
      simpa [Nat.add_comm] using (multiple_succ_mem_holes (p:=d) (j:=1) (by omega) (by omega))
    · refine ⟨d+1, by omega, ?_⟩
      rw [Nat.mul_comm (d+1) d, Nat.add_comm]
      exact endpoint_mem_holes d
  · obtain ⟨i, hi, hip, hmod⟩ := exists_one_mod hp hd hlt s
    let u := s+i*d
    let j := u/p
    have hu : u = j*p+1 := by
      have heq := Nat.mod_add_div u p
      change u%p=1 at hmod
      rw [hmod, Nat.mul_comm p _, Nat.add_comm] at heq
      exact heq.symm
    have hun : u+d ≤ p*(p+1)+2 := by
      have hle : (i+1)*d ≤ (p+1)*d := Nat.mul_le_mul_right d (Nat.succ_le_succ hip)
      rw [Nat.add_mul i 1, Nat.one_mul] at hle
      dsimp [u]
      omega
    have hupos : 1 < u := by
      have := Nat.mul_pos hi hd
      dsimp [u]
      omega
    have hj : 1 ≤ j := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hz
      rw [hz, Nat.zero_mul] at hu
      omega
    by_cases hjp : j ≤ p
    · refine ⟨i, by omega, ?_⟩
      change u ∈ holes p
      rw [hu]
      exact multiple_succ_mem_holes hj hjp
    · have hlarge := Nat.mul_le_mul_right p (show p+1 ≤ j by omega)
      rw [Nat.mul_comm (p+1) p] at hlarge
      have hend : u+d=p*(p+1)+2 := by omega
      refine ⟨i+1, by omega, ?_⟩
      rw [Nat.succ_mul, ← Nat.add_assoc]
      change u+d ∈ holes p
      rw [hend]
      exact endpoint_mem_holes p

/-- The AP-free complement of the reflected coloring gives the stated lower bound. -/
theorem lower {p : ℕ} (hp : p.Prime) :
    p^2+1 ≤ Erdos142.r (p+2) (p*(p+1)+2) := by
  have hb := lower_of_hitting (k:=p+2) (by omega) (holes p) (holes_subset hp.two_le)
    (holes_card hp.two_le) (hits hp)
  rw [show p*(p+1)+2-(p+1)=p^2+1 by
    rw [Nat.mul_add, Nat.mul_one, pow_two]
    omega] at hb
  exact hb


end E142Mixed31

namespace E142Sublinear

/-- The interval admits a transversal of size at most `k - 1` for its length-`k` progressions. -/
def SmallCover (k N : ℕ) : Prop :=
  ∃ B ⊆ Finset.Icc 1 N, B.card ≤ k - 1 ∧ Hits k N B

end E142Sublinear

namespace E142Sublinear

theorem free_complement_of_hits {k N : ℕ} {B : Finset ℕ} (hk : 2 ≤ k) (H : Hits k N B) :
    ((Finset.Icc 1 N \ B : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro T hsub hAP
  obtain ⟨a, d, hc, ht⟩ := hAP
  have hmem (i : ℕ) (hi : i < k) : a + i*d ∈ T := by
    rw [ht]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  by_cases hd : d = 0
  · have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [ht, hd]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    simpa [hs] using hc.ge
  · have hm (i : ℕ) (hi : i < k) := Finset.mem_sdiff.mp (hsub (hmem i hi))
    have hbnd (i : ℕ) (hi : i < k) := Finset.mem_Icc.mp (hm i hi).1
    obtain ⟨i, hi, hh⟩ := H a d (by simpa using (hbnd 0 (by omega)).1)
      (by omega) (hbnd (k-1) (by omega)).2
    exact ((hm i hi).2 hh).elim

theorem no_smallCover_iff_r {k N : ℕ} (hk : 2 ≤ k) :
    ¬ SmallCover k N ↔ k ≤ N ∧ Erdos142.r k N ≤ N-k := by
  constructor
  · intro h
    have hN : k ≤ N := by
      by_contra! hlt
      apply h
      refine ⟨Finset.Icc 1 N, Finset.Subset.rfl, ?_, ?_⟩
      · rw [Nat.card_Icc]
        omega
      · intro a d ha hd he
        exact ⟨0, by omega, by simp only [Nat.zero_mul, Nat.add_zero, Finset.mem_Icc]; omega⟩
    exact ⟨hN, r_le_of_no_small_cover hk hN (fun B hB hc H => h ⟨B, hB, hc, H⟩)⟩
  · rintro ⟨hN,hr⟩ ⟨B,hB,hc,H⟩
    have hle : (Finset.Icc 1 N \ B).card ≤ Erdos142.r k N := by
      apply le_csSup
      · refine ⟨N, ?_⟩
        rintro _ ⟨U, hU, _, rfl⟩
        exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
      · exact ⟨_, Finset.sdiff_subset, free_complement_of_hits hk H, rfl⟩
    rw [Finset.card_sdiff_of_subset hB, Nat.card_Icc] at hle
    omega

end E142Sublinear

namespace E142Sublinear

/-- Intersect a cover with a shorter initial interval. -/
theorem SmallCover.restrict {k M N : ℕ} (H : SmallCover k N) (hMN : M ≤ N) :
    SmallCover k M := by
  obtain ⟨B, _, hcard, hB⟩ := H
  refine ⟨B ∩ Finset.Icc 1 M, Finset.inter_subset_right,
    (Finset.card_le_card Finset.inter_subset_left).trans hcard, ?_⟩
  intro a d ha hd hend
  obtain ⟨j, hj, hmem⟩ := hB a d ha hd (hend.trans hMN)
  have := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
  exact ⟨j, hj, Finset.mem_inter.mpr ⟨hmem, Finset.mem_Icc.mpr (by omega)⟩⟩

/-- Every cover of the first `m*k` integers meets each of the `m` disjoint
blocks of `k` consecutive integers. -/
theorem card_ge_of_hits_blocks {k m : ℕ} {B : Finset ℕ}
    (hk : 1 ≤ k) (H : Hits k (m*k) B) : m ≤ B.card := by
  classical
  have ex (i : Fin m) : ∃ x : B, i.val*k < (x : ℕ) ∧ (x : ℕ) ≤ (i.val+1)*k := by
    have hn := Nat.mul_le_mul_right k (show i.val + 1 ≤ m from i.isLt)
    rw [Nat.add_mul, one_mul] at hn ⊢
    obtain ⟨j, hj, hmem⟩ := H (i.val*k+1) 1 (by omega) (by omega) (by omega)
    exact ⟨⟨_, hmem⟩, by dsimp; omega, by dsimp; omega⟩
  choose f hf using ex
  have hf' : Function.Injective f := by
    intro i j heq
    apply Fin.ext
    have hij (u v : Fin m) (he : f u = f v) : v.val ≤ u.val := by
      by_contra! h
      have hbound := Nat.mul_le_mul_right k (show u.val+1 ≤ v.val from h)
      have hx := (hf u).2
      rw [he] at hx
      exact (not_lt_of_ge (hx.trans hbound)) (hf v).1
    exact Nat.le_antisymm (hij j i heq.symm) (hij i j heq)
  simpa using Fintype.card_le_of_injective f hf'

theorem no_smallCover_square {k : ℕ} (hk : 2 ≤ k) : ¬ SmallCover k (k*k) := by
  rintro ⟨B, _, hcard, H⟩
  have := card_ge_of_hits_blocks (by omega) H
  omega

/-- Obstructions start at the least endpoint in the definition of `mixedThreshold`. -/
theorem mixedThreshold_le_iff_no_smallCover {k N : ℕ} (hk : 2 ≤ k) :
    mixedThreshold k ≤ N ↔ ¬ SmallCover k N := by
  let S : Set ℕ := {n | k ≤ n ∧ Erdos142.r k n ≤ n-k}
  have hS : S.Nonempty := ⟨k*k, (no_smallCover_iff_r hk).mp (no_smallCover_square hk)⟩
  have hfirst : ¬ SmallCover k (mixedThreshold k) :=
    (no_smallCover_iff_r hk).mpr (Nat.sInf_mem hS)
  constructor
  · exact fun h H => hfirst (H.restrict h)
  · exact fun h => Nat.sInf_le (s := S) ((no_smallCover_iff_r hk).mp h)

end E142Sublinear

namespace E142Sublinear

theorem prime_predecessor_smallCover {p : ℕ} (hp : p.Prime) :
    SmallCover (p + 2) (p * (p + 1) + 2) := by
  refine ⟨E142Mixed31.holes p, E142Mixed31.holes_subset hp.two_le, ?_, E142Mixed31.hits hp⟩
  rw [E142Mixed31.holes_card hp.two_le]
  omega

theorem prime_threshold_lower {p : ℕ} (hp : p.Prime) :
    p * (p + 1) + 3 ≤ mixedThreshold (p + 2) := by
  by_contra! h
  have he : mixedThreshold (p + 2) ≤ p * (p + 1) + 2 := by omega
  exact (mixedThreshold_le_iff_no_smallCover (by omega)).mp he (prime_predecessor_smallCover hp)

end E142Sublinear

namespace E142Sublinear

theorem mixedPalette_card {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Option (Fin (k - 1))) = k := by
  simp
  omega

/-- The distinguished color class of a coloring of the actual finite interval. -/
noncomputable def longClass {k N : ℕ}
    (c : ↥(Finset.Icc 1 N) → Option (Fin (k - 1))) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun x => ∃ hx : x ∈ Finset.Icc 1 N, c ⟨x,hx⟩ = none)

theorem mem_longClass {k N x : ℕ} (c : ↥(Finset.Icc 1 N) → Option (Fin (k - 1)))
    (hx : x ∈ Finset.Icc 1 N) : x ∈ longClass c ↔ c ⟨x,hx⟩ = none := by
  classical
  change (x ∈ (Finset.Icc 1 N).filter _) ↔ _
  rw [Finset.mem_filter]
  exact ⟨fun ⟨_, ⟨_, h⟩⟩ => h, fun h => ⟨hx, hx, h⟩⟩

/-- A coloring avoiding the mixed length vector `(k,2,…,2)`. On the line, every
pair of distinct integers forms a two-term arithmetic progression. -/
def AvoidingMixedColoring (k N : ℕ) : Prop :=
  ∃ c : ↥(Finset.Icc 1 N) → Option (Fin (k - 1)),
    ((longClass c : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ∧
    ∀ (x y : ↥(Finset.Icc 1 N)) (i : Fin (k - 1)), c x = some i → c y = some i → x = y

theorem avoidingMixedColoring_iff_smallCover {k N : ℕ} (hk : 2 ≤ k) :
    AvoidingMixedColoring k N ↔ SmallCover k N := by
  classical
  constructor
  · rintro ⟨c, hfree, hcolor⟩
    let B := Finset.Icc 1 N \ longClass c
    have hBD : B ⊆ Finset.Icc 1 N := Finset.sdiff_subset
    have exists_tag (x : ↥B) : ∃ i, c ⟨x.val, hBD x.property⟩ = some i := by
      cases hc : c ⟨x.val, hBD x.property⟩ with
      | none =>
        exact False.elim ((Finset.mem_sdiff.mp x.property).2
          ((mem_longClass c (hBD x.property)).mpr hc))
      | some i => exact ⟨i, rfl⟩
    choose tag htag using exists_tag
    have hinj : Function.Injective tag := by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : ↥(Finset.Icc 1 N) => z.val)
        (hcolor ⟨x.val, hBD x.property⟩ ⟨y.val, hBD y.property⟩
        (tag x) (htag x) ((htag y).trans (congrArg some hxy.symm)))
    refine ⟨B, hBD, ?_, hits_complement_of_free hk hfree⟩
    simpa using Fintype.card_le_of_injective tag hinj
  · rintro ⟨B, hBD, hsize, hhit⟩
    obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥B ≤ Fintype.card (Fin (k - 1)) by simpa using hsize)
    let c (x : ↥(Finset.Icc 1 N)) : Option (Fin (k - 1)) :=
      if hx : x.val ∈ B then some (tag ⟨x.val,hx⟩) else none
    have hlong : longClass c = Finset.Icc 1 N \ B := by
      ext x
      by_cases hx : x ∈ Finset.Icc 1 N
      · rw [mem_longClass c hx, Finset.mem_sdiff]
        by_cases hb : x ∈ B <;> simp [c,hb,hx]
      · simp [longClass,hx]
    refine ⟨c, ?_, ?_⟩
    · rw [hlong]
      exact free_complement_of_hits hk hhit
    · intro x y i hxi hyi
      by_cases hx : x.val ∈ B
      · by_cases hy : y.val ∈ B
        · have he : tag ⟨x.val,hx⟩ = tag ⟨y.val,hy⟩ := by
            simpa [c,hx,hy] using hxi.trans hyi.symm
          exact Subtype.ext (congrArg (fun z : ↥B => z.val) (tag.injective he))
        · simp [c,hy] at hyi
      · simp [c,hx] at hxi

/-- The least interval length forcing the diagonal mixed van der Waerden pattern. -/
noncomputable def w2Diagonal (k : ℕ) : ℕ := sInf {N : ℕ | ¬ AvoidingMixedColoring k N}

theorem w2Diagonal_eq_mixedThreshold {k : ℕ} (hk : 2 ≤ k) :
    w2Diagonal k = mixedThreshold k := by
  unfold w2Diagonal mixedThreshold
  congr 1
  ext N
  exact (not_congr (avoidingMixedColoring_iff_smallCover hk)).trans (no_smallCover_iff_r hk)

theorem w2Diagonal_le_iff {k N : ℕ} (hk : 2 ≤ k) :
    w2Diagonal k ≤ N ↔ ¬ AvoidingMixedColoring k N := by
  rw [w2Diagonal_eq_mixedThreshold hk, mixedThreshold_le_iff_no_smallCover hk,
    avoidingMixedColoring_iff_smallCover hk]

theorem w2Diagonal_le_iff_r {k N : ℕ} (hk : 2 ≤ k) :
    w2Diagonal k ≤ N ↔ k ≤ N ∧ Erdos142.r k N ≤ N-k :=
  (w2Diagonal_le_iff hk).trans
    ((not_congr (avoidingMixedColoring_iff_smallCover hk)).trans (no_smallCover_iff_r hk))

theorem apFree_two_iff_subsingleton (S : Set ℕ) : S.IsAPOfLengthFree 2 ↔ S.Subsingleton := by
  constructor
  · intro hf x hx y hy
    have no_pair {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) : False := by
      have hsub : ({a,b} : Set ℕ) ⊆ S := Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
      exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hf _ hsub (Nat.isAPOfLength_pair hab))
    rcases lt_trichotomy x y with h | h | h
    · exact (no_pair hx hy h).elim
    · exact h
    · exact (no_pair hy hx h).elim
  · intro hs T hsub hap
    obtain ⟨_, _, he, _⟩ := hap
    rw [← he]
    exact Set.encard_le_one_iff_subsingleton.mpr (fun _ hx _ hy => hs (hsub hx) (hsub hy))

/-- A short fiber as a set of natural numbers (so the official AP predicate applies). -/
def shortFiber {k N : ℕ} (c : ↥(Finset.Icc 1 N) → Option (Fin (k - 1)))
    (i : Fin (k-1)) : Set ℕ := Subtype.val '' {x | c x = some i}

theorem avoidingMixedColoring_iff_apFree_fibers {k N : ℕ} :
    AvoidingMixedColoring k N ↔
      ∃ c : ↥(Finset.Icc 1 N) → Option (Fin (k - 1)),
        ((longClass c : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ∧
          ∀ i, (shortFiber c i).IsAPOfLengthFree 2 := by
  constructor
  · rintro ⟨c,hf,hc⟩
    refine ⟨c,hf,fun i => (apFree_two_iff_subsingleton _).mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact congrArg (fun z : ↥(Finset.Icc 1 N) => z.val) (hc x y i hx hy)
  · rintro ⟨c,hf,hc⟩
    refine ⟨c,hf,fun x y i hx hy => Subtype.ext ?_⟩
    exact (apFree_two_iff_subsingleton _).mp (hc i) ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩

end E142Sublinear

namespace E142Sublinear

open Filter Asymptotics

/-- A small hitting set in the critical strip forces every trial bound. -/
theorem square_cover {k x u : ℕ} (hk : 5 ≤ k) (ho : k%2=1) (hx : x ≤ k-2)
    (hu : 3 ≤ u) (hut : 2*u ≤ k-3) {B : Finset ℕ}
    (hb : B ⊆ Finset.Icc 1 (diagonalBase k+x)) (hc : B.card ≤ k-1)
    (H : Hits k (diagonalBase k+x) B) :
    x ≤ 3*k.minFac+3 + 6*u + 3*k/(u+1) := by
  have hbase := diagonalBase_eq (by omega : 3 ≤ k)
  have hlong := length_le_diagonalBase hk
  obtain ⟨C,hs,hc',hH⟩ := pad_cover (by omega) hb hc H
  have hL := large_gap_count hk ho (by omega : (k-3)*k ≤ diagonalBase k+x) C hs hc' hH
  have h := square_cover_offset_bound hk hx hu hut (by omega) hs hc' hH hL
  omega

/-- At the first excluded offset the official extremal function requires k deletions. -/
theorem sqrt_endpoint_r_bound {k : ℕ} (hk : 169 ≤ k) (ho : k%2=1) (hnp : ¬k.Prime) :
    Erdos142.r k (diagonalBase k + (sqrtEnvelope k + 1)) ≤
      diagonalBase k + (sqrtEnvelope k + 1) - k := by
  have hlong := length_le_diagonalBase (by omega : 5 ≤ k)
  apply r_le_of_no_small_cover (by omega) (by omega)
  intro B hb hc H
  have h := sqrt_bound_of_certificate hk hnp (fun u hu hut =>
    square_cover (by omega : 5 ≤ k) ho (sqrt_endpoint_in_strip hk) hu (by omega) hb hc H)
  omega

/-- The mixed threshold has an explicit square-root upper error for odd composite k. -/
theorem mixedThreshold_le_sqrt {k : ℕ} (hk : 169 ≤ k) (ho : k%2=1) (hnp : ¬k.Prime) :
    mixedThreshold k ≤ diagonalBase k + (sqrtEnvelope k + 1) := by
  have hlong := length_le_diagonalBase (by omega : 5 ≤ k)
  exact mixedThreshold_le_of_r (by omega) (sqrt_endpoint_r_bound hk ho hnp)

/-- Quantitative bound stated in terms of the actual k-color mixed van der Waerden number. -/
theorem w2Diagonal_le_sqrt {k : ℕ} (hk : 169 ≤ k) (ho : k%2=1) (hnp : ¬k.Prime) :
    w2Diagonal k ≤ (k-2)*(k-1) + 12*Nat.sqrt k + 6 := by
  rw [w2Diagonal_eq_mixedThreshold (by omega)]
  simpa only [diagonalBase, sqrtEnvelope, Nat.add_assoc] using mixedThreshold_le_sqrt hk ho hnp

/-- Explicit two-sided bounds on the prime subfamily of Conjecture 4.1. -/
theorem prime_w2_bounds {p : ℕ} (hp : p.Prime) (hk : 169 ≤ p+2) (hnp : ¬(p+2).Prime) :
    p*(p+1)+3 ≤ w2Diagonal (p+2) ∧
      w2Diagonal (p+2) ≤ p*(p+1)+12*Nat.sqrt (p+2)+6 := by
  have ho : (p+2)%2=1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  constructor
  · rw [w2Diagonal_eq_mixedThreshold (by omega)]
    exact prime_threshold_lower hp
  · simpa only [Nat.add_sub_cancel, show p+2-1=p+1 by omega] using w2Diagonal_le_sqrt hk ho hnp

/-- The positive part of the error is O(√k) for all odd composite k. -/
theorem mixedThreshold_sqrt_asymptotics :
    let F := atTop ⊓ Filter.principal {k : ℕ | k%2=1 ∧ ¬k.Prime}
    let E := fun k : ℕ => ((mixedThreshold k-diagonalBase k : ℕ) : ℝ)
    E =O[F] (fun k : ℕ => (k:ℝ)^(1/2:ℝ)) ∧ E =o[F] (fun k : ℕ => (k:ℝ)) := by
  dsimp only
  apply sqrt_error_asymptotics inf_le_left (fun k => mixedThreshold k-diagonalBase k)
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 169] with k hk hindex
  obtain ⟨ho,hnp⟩ := hindex
  have := mixedThreshold_le_sqrt hk ho hnp
  omega

/-- Along the conjectured subfamily this is a bound for the signed real error. -/
theorem prime_w2_sqrt_asymptotics :
    let F := atTop ⊓ Filter.principal {k : ℕ | (k-2).Prime ∧ ¬k.Prime}
    let E := fun k : ℕ => (w2Diagonal k : ℝ) - (diagonalBase k : ℝ)
    E =O[F] (fun k : ℕ => (k:ℝ)^(1/2:ℝ)) ∧ E =o[F] (fun k : ℕ => (k:ℝ)) := by
  dsimp only
  let F := atTop ⊓ Filter.principal {k : ℕ | (k-2).Prime ∧ ¬k.Prime}
  have hO : (fun k : ℕ => (w2Diagonal k : ℝ) - (diagonalBase k : ℝ))
      =O[F] (fun k : ℕ => (k:ℝ)^(1/2:ℝ)) := by
    apply isBigO_iff.mpr
    refine ⟨13, ?_⟩
    change ∀ᶠ k in atTop ⊓ Filter.principal {k : ℕ | (k-2).Prime ∧ ¬k.Prime}, _
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 169] with k hk hindex
    obtain ⟨hp,hnp⟩ := hindex
    have hke : k-2+2=k := by omega
    have ho : k%2=1 := by rcases hp.eq_two_or_odd with h | h <;> omega
    have low := prime_threshold_lower hp
    rw [hke, show k-2+1=k-1 by omega, ← w2Diagonal_eq_mixedThreshold (by omega)] at low
    have high := mixedThreshold_le_sqrt hk ho hnp
    rw [← w2Diagonal_eq_mixedThreshold (by omega)] at high
    have hlow : diagonalBase k ≤ w2Diagonal k := by unfold diagonalBase; omega
    have hpos : (0:ℝ) ≤ (w2Diagonal k:ℝ) - (diagonalBase k:ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast hlow)
    have hhigh : (w2Diagonal k:ℝ) ≤ (diagonalBase k:ℝ) + ((sqrtEnvelope k+1:ℕ):ℝ) := by
      exact_mod_cast high
    simp only [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
    linarith [sqrt_endpoint_le_rpow hk]
  exact ⟨hO, hO.trans_isLittleO (sqrt_rpow_isLittleO_id.mono inf_le_left)⟩

end E142Sublinear

namespace E142Sublinear

/-- Count the admissible intermediate gap sizes by their actual number in an interval of
    length `u`. Exceptional indices and indices with deficit exceeding `u` have separate budgets. -/
theorem sparse_deficit_count {k u x L Mbad D M : ℕ} (g : ℕ → ℕ) (ok : ℕ → Prop)
    [DecidablePred ok] (hk : 5 ≤ k) (_hu : 3 ≤ u) (_huk : u < k-1)
    (hg : ∀ i ∈ Finset.range (k-2), g i ≤ k)
    (hL : ((Finset.range (k-2)).filter (fun i => k-2 < g i)).card ≤ L)
    (hx : ((Finset.range (k-2)).filter (fun i => g i = k-2)).card + x ≤ k-1)
    (hbad : ((Finset.range (k-2)).filter (fun i => ¬ ok (g i))).card ≤ Mbad)
    (hm : ∀ s : ℕ, 3 ≤ s → s ≤ u →
      ((Finset.range (k-2)).filter (fun i => g i = k-s)).card ≤ M)
    (hD : ∑ i ∈ Finset.range (k-2), (k-g i) ≤ D) :
    x ≤ 1+L+Mbad+M*((Finset.Ico (k-u) ((k-u)+u)).filter ok).card+D/(u+1) := by
  let I := Finset.range (k-2)
  let V := (Finset.Ico (k-u) ((k-u)+u)).filter ok
  let high := I.filter (fun i => k-2 < g i)
  let eq := I.filter (fun i => g i = k-2)
  let bad := I.filter (fun i => ¬ ok (g i))
  let mid := I.filter (fun i => ok (g i) ∧ 3 ≤ k-g i ∧ k-g i ≤ u)
  let far := I.filter (fun i => u < k-g i)
  have cover : I ⊆ high ∪ eq ∪ bad ∪ mid ∪ far := by
    intro i hi
    simp only [Finset.mem_union, high, eq, bad, mid, far, Finset.mem_filter, hi, true_and]
    by_cases hh : k-2 < g i
    · exact Or.inl (Or.inl (Or.inl (Or.inl hh)))
    by_cases he : g i = k-2
    · exact Or.inl (Or.inl (Or.inl (Or.inr he)))
    by_cases hf : u < k-g i
    · exact Or.inr hf
    by_cases ho : ok (g i)
    · exact Or.inl (Or.inr ⟨ho, by omega, by omega⟩)
    · exact Or.inl (Or.inl (Or.inr ho))
  have hsize : k-2 ≤ high.card + eq.card + bad.card + mid.card + far.card := by
    have c := Finset.card_le_card cover
    have a := Finset.card_union_le (high ∪ eq ∪ bad ∪ mid) far
    have b := Finset.card_union_le (high ∪ eq ∪ bad) mid
    have e := Finset.card_union_le (high ∪ eq) bad
    have f := Finset.card_union_le high eq
    have hI : I.card = k-2 := Finset.card_range _
    omega
  have hmid : mid.card ≤ M*V.card := calc
    mid.card = ∑ a ∈ V, (mid.filter (fun i => g i = a)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro i hi
      obtain ⟨hiI,hok,hlo,hup⟩ := Finset.mem_filter.mp hi
      have hgi := hg i hiI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hok⟩
    _ ≤ ∑ _a ∈ V, M := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨halow,hahigh⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
      by_cases hl : 3 ≤ k-a
      · have hsub : mid.filter (fun i => g i=a) ⊆ I.filter (fun i => g i=k-(k-a)) := by
          intro i hi
          obtain ⟨him,he⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp him).1, by omega⟩
        exact (Finset.card_le_card hsub).trans (hm (k-a) hl (by omega))
      · have hempty : mid.filter (fun i => g i = a) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨him,he⟩ := Finset.mem_filter.mp hi
          have hlo := (Finset.mem_filter.mp him).2.2.1
          omega
        simp [hempty]
    _ = M*V.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have hfar : far.card ≤ D/(u+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos u)).mpr
    calc
      far.card*(u+1) = ∑ _i ∈ far, (u+1) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ i ∈ far, (k-g i) := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ I, (k-g i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ D := hD
  change high.card ≤ L at hL
  change eq.card+x ≤ k-1 at hx
  change bad.card ≤ Mbad at hbad
  change x ≤ 1+L+Mbad+M*V.card+D/(u+1)
  omega

end E142Sublinear

namespace E142Sieve
open Finset Filter
open scoped Topology

theorem coprime_interval_le (a U : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    ((Ico a (a+U)).filter (fun x => Q.Coprime x)).card ≤ (U/Q+1)*Q.totient := by
  simpa only [Nat.mul_comm] using Nat.Ico_filter_coprime_le a U hQ.ne'

theorem coprime_interval_le_real (a U : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    (((Ico a (a+U)).filter (fun x => Q.Coprime x)).card : ℝ) ≤
      (Q.totient / (Q : ℝ))*U + Q.totient := by
  calc _ ≤ ((U/Q : ℕ)+1 : ℝ)*Q.totient := by exact_mod_cast coprime_interval_le a U hQ
       _ ≤ ((U : ℝ)/Q+1)*Q.totient := by
         gcongr
         exact Nat.cast_div_le
       _ = _ := by ring

theorem tendsto_sum_prime_reciprocals :
    Tendsto (fun M : ℕ => ∑ p ∈ M.primesLE, (1 : ℝ)/p) atTop atTop := by
  let f := Set.indicator {p : ℕ | p.Prime} (fun p : ℕ => (1 : ℝ)/p)
  have hf (p : ℕ) : 0 ≤ f p := Set.indicator_nonneg (by intro i h; positivity) p
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp not_summable_one_div_on_primes
  have heq (M : ℕ) : ∑ p ∈ Finset.range (M+1), f p = ∑ p ∈ M.primesLE, (1 : ℝ)/p := by
    simp [f,Nat.primesLE,Nat.primesBelow,Finset.sum_filter,Set.indicator_apply]
  exact (h.comp (tendsto_add_atTop_nat 1)).congr (fun n => heq n)

theorem primorial_density_le_exp (M : ℕ) :
    (primorial M).totient / (primorial M : ℝ) ≤
      Real.exp (-(∑ p ∈ M.primesLE, (1 : ℝ)/p)) := by
  have hφ := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors (primorial M))
  push_cast at hφ
  rw [primeFactors_primorial] at hφ
  have hpos : (0 : ℝ) < primorial M := by exact_mod_cast primorial_pos M
  rw [hφ, mul_div_cancel_left₀ _ hpos.ne', ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  · intro p hp
    simpa only [one_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹)

theorem tendsto_primorial_density :
    Tendsto (fun M : ℕ => (primorial M).totient / (primorial M : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) primorial_density_le_exp
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_sum_prime_reciprocals

theorem exists_small_primorial_density {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ M ≥ N, (primorial M).totient / (primorial M : ℝ) < ε :=
  ((eventually_ge_atTop N).and (tendsto_primorial_density.eventually_lt_const he)).exists

theorem exists_sparse_coprime_intervals {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ M ≥ N, ∀ a U : ℕ,
      (((Ico a (a+U)).filter (fun x => (primorial M).Coprime x)).card : ℝ) ≤
        ε*U + (primorial M).totient := by
  obtain ⟨M,hM,hφ⟩ := exists_small_primorial_density he N
  exact ⟨M,hM, fun a U => (coprime_interval_le_real a U (primorial_pos M)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hφ.le (Nat.cast_nonneg U)) _)⟩

theorem coprime_primorial_iff (M x : ℕ) :
    (primorial M).Coprime x ↔ ∀ p ≤ M, p.Prime → ¬p ∣ x := by
  constructor
  · intro h p hp hprime hpx
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hprime.dvd_primorial_iff.mpr hp,hpx⟩ h
  · intro h
    by_contra hc
    obtain ⟨p,hp,hpQ,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact h p (hp.dvd_primorial_iff.mp hpQ) hp hpx

/-- Count any set of admissible differences in a closed window, independently of its location. -/
theorem admissible_gaps_le {M k U : ℕ} {D : Finset ℕ} (hU : U ≤ k)
    (hD : D ⊆ Icc (k-U) k) (hprime : ∀ d ∈ D, ∀ p ≤ M, p.Prime → ¬p ∣ d) :
    (D.card : ℝ) ≤ ((primorial M).totient / (primorial M : ℝ))*(U+1) +
      (primorial M).totient := by
  have hsub : D ⊆ (Ico (k-U) ((k-U)+(U+1))).filter (fun d => (primorial M).Coprime d) := by
    intro d hd
    have hh := mem_Icc.mp (hD hd)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.1,by omega⟩,(coprime_primorial_iff M d).mpr (hprime d hd)⟩
  have hle : (D.card : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub)
  simpa using hle.trans (coprime_interval_le_real (k-U) (U+1) (primorial_pos M))

end E142Sieve

namespace E142PrimeGap

open E142Sublinear

theorem heavy_count {k L : ℕ} (H : Finset ℕ)
    (hh : ∀ t < L, (H ∩ E142Sublinear.block k t).Nonempty) :
    ((Finset.range L).filter fun t => 1 < (H ∩ E142Sublinear.block k t).card).card + L ≤
      H.card := by
  calc
    _ = ∑ t ∈ Finset.range L, ((if 1 < (H ∩ E142Sublinear.block k t).card then 1 else 0) + 1) := by
      simp [Finset.sum_add_distrib]
    _ ≤ ∑ t ∈ Finset.range L, (H ∩ E142Sublinear.block k t).card := by
      apply Finset.sum_le_sum
      intro t ht
      have := Finset.card_pos.mpr (hh t (Finset.mem_range.mp ht))
      split <;> omega
    _ = (H ∩ Finset.Icc 1 (L*k)).card := E142Sublinear.sum_block_card H k L
    _ ≤ _ := Finset.card_mono Finset.inter_subset_left


private lemma forbid_jump {k N d t x l : ℕ} {H : Finset ℕ}
    (hk : 0 < k) (hd : 2 ≤ d) (ht : (t+d)*k ≤ N)
    (HH : Hits k N H) (hc : ∀ j < d, (H ∩ block k (t+j)).card = 1)
    (hx : x ∈ H ∩ block k t) (hl : 0 < l) (hlk : l ≤ k) (hdiv : d ∣ l) :
    x+l ∉ H := by
  have hend : t*k+1+k*d ≤ N+1 := by
    rw [Nat.add_mul, Nat.mul_comm d k] at ht
    omega
  have inj := window_mod_injective hk (by omega : 0 < d) (Nat.le_add_left 1 (t*k)) hend
    (fun a ha he => HH a d ha (by omega) he) (window_card_of_singletons hc)
  have hxI := Finset.mem_Ico.mp (Finset.mem_inter.mp hx).2
  rw [Nat.succ_mul] at hxI
  have htwo := Nat.mul_le_mul_left k hd
  rw [Nat.mul_two] at htwo
  intro hy
  have heq : x = x+l := inj (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
      Finset.mem_Ico.mpr (by omega)⟩)
    (Finset.mem_inter.mpr ⟨hy, Finset.mem_Ico.mpr (by omega)⟩)
    (by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv])
  omega

private lemma different_blocks {k t u x : ℕ} (ht : x ∈ block k t) (hu : x ∈ block k u) : t=u := by
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp ht
  obtain ⟨hl',hr'⟩ := Finset.mem_Ico.mp hu
  by_contra h
  rcases lt_or_gt_of_ne h with h₁ | h₂
  · have : (t+1)*k ≤ u*k := Nat.mul_le_mul_right k h₁
    omega
  · have : (u+1)*k ≤ t*k := Nat.mul_le_mul_right k h₂
    omega



lemma one_or_prime_of_no_small_factor {k d : ℕ} (hd : 0 < d) (hdk : d ≤ k)
    (hf : ¬ ∃ q : ℕ, 2 ≤ q ∧ q ≤ Nat.sqrt k ∧ q ∣ d) : d = 1 ∨ d.Prime := by
  by_cases h : d = 1
  · exact Or.inl h
  · exact Or.inr (Nat.prime_def_le_sqrt.mpr ⟨by omega, fun q hq hqd hdiv =>
      hf ⟨q, hq, hqd.trans (Nat.sqrt_le_sqrt hdk), hdiv⟩⟩)

lemma factor_above_prime {k ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hlargest : ∀ p : ℕ, Nat.Prime p → p ≤ k → p ≤ ℓ)
    {d : ℕ} (hℓd : ℓ < d) (hdk : d ≤ k) :
    ∃ q : ℕ, 2 ≤ q ∧ q ≤ Nat.sqrt k ∧ q ∣ d := by
  by_contra hf
  have htwo := hℓ.two_le
  rcases one_or_prime_of_no_small_factor (by omega : 0 < d) hdk hf with h | h
  · omega
  · exact hℓd.not_ge (hlargest d h hdk)


/-- Hole values starting a marked jump, counted without requiring consecutiveness.
Every marked distance has a divisor between 2 and Q. -/
theorem marked_start_count {k N L Q : ℕ} (hk : 2 ≤ k) (hN : L*k ≤ N)
    (H : Finset ℕ) (HH : Hits k N H) (F : ℕ → Prop) [DecidablePred F]
    (hfac : ∀ l, 0 < l → l ≤ k → F l → ∃ d, 2 ≤ d ∧ d ≤ Q ∧ d ∣ l) :
    (H.filter (fun a => ∃ l ∈ Finset.Icc 1 k, F l ∧ a+l ∈ H)).card ≤
      (H.card-L+1)*Q + (H.card-L) := by
  classical
  let U := H.filter (fun a => ∃ l ∈ Finset.Icc 1 k, F l ∧ a+l ∈ H)
  let E := (Finset.range L).filter (fun t => 1 < (H ∩ block k t).card)
  have nonempty (t : ℕ) (ht : t<L) : (H ∩ block k t).Nonempty := by
    have hend := Nat.mul_le_mul_right k (show t+1 ≤ L by omega)
    rw [Nat.succ_mul] at hend
    obtain ⟨i,hi,hx⟩ := HH (t*k+1) 1 (by omega) (by omega) (by omega)
    refine ⟨t*k+1+i*1, Finset.mem_inter.mpr ⟨hx, Finset.mem_Ico.mpr ?_⟩⟩
    rw [Nat.succ_mul]
    omega
  have hE : E.card + L ≤ H.card := heavy_count H nonempty
  let bad := badStarts L Q E
  let G := Finset.range L \ bad
  have hbad : bad.card ≤ Q+E.card*Q := card_badStarts_le _ _ _
  have hbsub : bad ⊆ Finset.range L := Finset.filter_subset _ _
  have hgc : G.card + bad.card = L := by
    simpa [G] using Finset.card_sdiff_add_card_eq_card hbsub
  let f (t : ℕ) : ℕ := if ht : t<L then (nonempty t ht).choose else 0
  have hpoint (t : ℕ) (ht : t<L) : f t ∈ H ∩ block k t := by
    simpa [f, ht] using (nonempty t ht).choose_spec
  have gt (t : ℕ) (ht : t∈G) := Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1
  have hmap : Set.MapsTo f (↑G : Set ℕ) (↑(H \ U) : Set ℕ) := by
    intro t ht
    have ht' := gt t ht
    have hnot : ¬(L < t+Q ∨ ∃ e ∈ E, t ≤ e ∧ e < t+Q) :=
      fun hn => (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht',hn⟩)
    have hwindow : t+Q ≤ L := by omega
    have hc (j : ℕ) (hj : j<Q) : (H ∩ block k (t+j)).card=1 := by
      have hcut : t+j<L := by omega
      have := Finset.card_pos.mpr (nonempty _ hcut)
      by_contra! hn
      exact hnot (Or.inr ⟨t+j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcut,by omega⟩,
        by omega, by omega⟩)
    have hx := hpoint t ht'
    apply Finset.mem_sdiff.mpr
    refine ⟨(Finset.mem_inter.mp hx).1, ?_⟩
    intro hu
    obtain ⟨l, hl, hF, hh⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hl
    obtain ⟨d, hd, hdQ, hdl⟩ := hfac l hlo hhi hF
    have hfin : (t+d)*k ≤ N := (Nat.mul_le_mul_right k (by omega)).trans hN
    exact forbid_jump (by omega) hd hfin HH (fun j hj => hc j (by omega)) hx hlo hhi hdl hh
  have hcount : G.card ≤ (H \ U).card := by
    apply Finset.card_le_card_of_injOn f hmap
    intro t ht u hu heq
    exact different_blocks (Finset.mem_inter.mp (hpoint t (gt t ht))).2
      (heq.symm ▸ (Finset.mem_inter.mp (hpoint u (gt u hu))).2)
  have split := Finset.card_sdiff_add_card_eq_card (show U ⊆ H from Finset.filter_subset _ _)
  have emul := Nat.mul_le_mul_right Q (show E.card ≤ H.card-L by omega)
  change U.card ≤ (H.card-L+1)*Q + (H.card-L)
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- If every marked gap has a divisor at most Q, few consecutive gaps are marked. -/
theorem marked_gap_count {k N L Q : ℕ} (hk : 2 ≤ k) (hN : L*k ≤ N)
    (H : Finset ℕ) (hb : H ⊆ Finset.Icc 1 N) (HH : Hits k N H)
    (F : ℕ → Prop) [DecidablePred F]
    (hfac : ∀ l, 0 < l → l ≤ k → F l → ∃ d, 2 ≤ d ∧ d ≤ Q ∧ d ∣ l) :
    ((Finset.range (H.card-1)).filter (fun i => F (gap H i))).card ≤
      (H.card-L+1)*Q + (H.card-L) := by
  classical
  apply le_trans ?_ (marked_start_count hk hN H HH F hfac)
  apply Finset.card_le_card_of_injOn (point H)
  · intro i hi
    obtain ⟨hr, hf⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hr
    have hnext : i+1<H.card := by omega
    have hle := gap_le_of_hits hk hb HH hnext
    have hstrict : point H i < point H (i+1) := point_strict (B:=H) (Nat.lt_succ_self i) hnext
    refine Finset.mem_filter.mpr ⟨point_mem (by omega : i < H.card),
      gap H i, Finset.mem_Icc.mpr ⟨?_, hle⟩, hf, ?_⟩
    · unfold gap
      omega
    · have he : point H i + gap H i = point H (i+1) := by unfold gap; omega
      rw [he]
      exact point_mem hnext
  · intro i hi j hj heq
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (point_strict (B:=H) hij (by omega)).ne heq
    · exact (point_strict (B:=H) hji (by omega)).ne heq.symm


/-- Except at a bounded number of consecutive gaps, a positive gap is one or a prime. -/
theorem composite_gap_count {k N L : ℕ} (hk : 2 ≤ k) (hN : L*k ≤ N)
    (H : Finset ℕ) (hb : H ⊆ Finset.Icc 1 N) (HH : Hits k N H) :
    ((Finset.range (H.card-1)).filter (fun i => gap H i ≠ 1 ∧ ¬(gap H i).Prime)).card ≤
      (H.card-L+1)*k.sqrt + (H.card-L) := by
  apply marked_gap_count hk hN H hb HH (fun d => d ≠ 1 ∧ ¬ d.Prime)
  intro d hd hdk hc
  by_contra h
  exact (one_or_prime_of_no_small_factor hd hdk h).elim hc.1 hc.2

/-- If ℓ is the largest prime at most k, all but O((k−ℓ+1)√k) consecutive gaps
are at most ℓ as soon as the interval contains ℓ−1 full k-blocks. -/
theorem previous_prime_gap_count {k ℓ N : ℕ} (hℓ : ℓ.Prime) (hℓk : ℓ ≤ k)
    (hlargest : ∀ p : ℕ, p.Prime → p ≤ k → p ≤ ℓ) (hN : (ℓ-1)*k ≤ N)
    (H : Finset ℕ) (hb : H ⊆ Finset.Icc 1 N) (hc : H.card=k-1) (HH : Hits k N H) :
    ((Finset.range (k-2)).filter (fun i => ℓ < gap H i)).card ≤
      (k-ℓ+1)*k.sqrt + (k-ℓ) := by
  have hk := hℓ.two_le.trans hℓk
  have G := marked_gap_count (Q:=k.sqrt) hk hN H hb HH (fun d => ℓ<d)
    (fun d _ hd hlt => factor_above_prime hℓ hlargest hlt hd)
  have hl2 := hℓ.two_le
  rw [hc, show k-1-1=k-2 by omega, show k-1-(ℓ-1)=k-ℓ by omega] at G
  exact G


end E142PrimeGap

namespace E142Sublinear

/-- A gap sharing a prime factor with the primorial has a divisor between
two and `M`, so it is counted by the marked-gap window estimate. -/
theorem noncoprime_gap_count_blocks {k N L M : ℕ} (hk : 2 ≤ k) (hN : L * k ≤ N)
    (B : Finset ℕ) (hb : B ⊆ Finset.Icc 1 N) (H : Hits k N B) :
    ((Finset.range (B.card - 1)).filter (fun i => ¬(primorial M).Coprime (gap B i))).card ≤
      (B.card - L + 1) * M + (B.card - L) := by
  apply E142PrimeGap.marked_gap_count hk hN B hb H (fun l => ¬(primorial M).Coprime l)
  intro l _ _ h
  rw [E142Sieve.coprime_primorial_iff] at h
  push Not at h
  obtain ⟨p, hpM, hprime, hdiv⟩ := h
  exact ⟨p, hprime.two_le, hpM, hdiv⟩

/-- For `k-1` holes and `k-3` full blocks, the number of exceptional
interior gaps is at most `3*M+2`. -/
theorem noncoprime_gap_count {k N M : ℕ} (hk : 5 ≤ k) (hN : (k - 3) * k ≤ N)
    (B : Finset ℕ) (hb : B ⊆ Finset.Icc 1 N) (hcard : B.card = k - 1)
    (H : Hits k N B) :
    ((Finset.range (k - 2)).filter (fun i => ¬(primorial M).Coprime (gap B i))).card ≤
      3 * M + 2 := by
  have he := noncoprime_gap_count_blocks (M := M) (by omega : 2 ≤ k) hN B hb H
  rwa [hcard, show k - 1 - 1 = k - 2 by omega, show k - 1 - (k - 3) = 2 by omega] at he

end E142Sublinear

namespace E142Uniform

open E142Sublinear

def win (k t d : ℕ) : Finset ℕ := Finset.Ico (t*k+1) (t*k+1+k*d)

lemma forbid_jump {k N d t x l : ℕ} {H : Finset ℕ}
    (hk : 0 < k) (hd : 2 ≤ d) (ht : (t+d)*k ≤ N)
    (HH : Hits k N H) (hc : ∀ j < d, (H ∩ block k (t+j)).card = 1)
    (hx : x ∈ H ∩ block k t) (hl : 0 < l) (hlk : l ≤ k) (hdiv : d ∣ l) :
    x+l ∉ H := by
  have hend : t*k+1+k*d ≤ N+1 := by
    rw [Nat.add_mul, Nat.mul_comm d k] at ht
    omega
  have inj := window_mod_injective hk (by omega : 0 < d) (Nat.le_add_left 1 (t*k)) hend
    (fun a ha he => HH a d ha (by omega) he) (window_card_of_singletons hc)
  have hxI := Finset.mem_Ico.mp (Finset.mem_inter.mp hx).2
  rw [Nat.succ_mul] at hxI
  have htwo := Nat.mul_le_mul_left k hd
  rw [Nat.mul_two] at htwo
  intro hy
  have heq : x = x+l := inj (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
      Finset.mem_Ico.mpr (by omega)⟩)
    (Finset.mem_inter.mpr ⟨hy, Finset.mem_Ico.mpr (by omega)⟩)
    (by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv])
  omega

lemma different_blocks {k t u x : ℕ} (ht : x ∈ block k t) (hu : x ∈ block k u) : t=u := by
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp ht
  obtain ⟨hl',hr'⟩ := Finset.mem_Ico.mp hu
  by_contra h
  rcases lt_or_gt_of_ne h with h₁ | h₂
  · have : (t+1)*k ≤ u*k := Nat.mul_le_mul_right k h₁
    omega
  · have : (u+1)*k ≤ t*k := Nat.mul_le_mul_right k h₂
    omega


end E142Uniform

namespace E142Uniform

open E142Sublinear

def regularStarts (L : ℕ) (E : Finset ℕ) : Finset ℕ :=
  (Finset.range (L-1)).filter fun t => t ∉ E ∧ t+1 ∉ E

lemma mem_regularStarts {L t : ℕ} {E : Finset ℕ} :
    t ∈ regularStarts L E ↔ t+1 < L ∧ t ∉ E ∧ t+1 ∉ E := by
  simp only [regularStarts, Finset.mem_filter, Finset.mem_range]
  rw [show t < L-1 ↔ t+1 < L by omega]

theorem regularStarts_card (L : ℕ) (E : Finset ℕ) :
    L-1 ≤ (regularStarts L E).card + 2*E.card := by
  let predE := E.image (fun t => t-1)
  have cover : Finset.range (L-1) ⊆ (regularStarts L E ∪ E) ∪ predE := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    by_cases h : t ∈ E
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    by_cases hs : t+1 ∈ E
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t+1, hs, by simp⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_regularStarts.mpr ⟨by omega,h,hs⟩))
  have h₀ := Finset.card_mono cover
  rw [Finset.card_range] at h₀
  have h₁ := Finset.card_union_le (regularStarts L E ∪ E) predE
  have h₂ := Finset.card_union_le (regularStarts L E) E
  have h₃ : predE.card ≤ E.card := Finset.card_image_le
  omega

theorem regularStarts_card_four {L : ℕ} {E : Finset ℕ} (he : E.card ≤ 2) :
    L-1 ≤ (regularStarts L E).card + 4 := by
  have := regularStarts_card L E
  omega

theorem regularStarts_deficiency {k : ℕ} {H E : Finset ℕ} (hc : H.card = k-1)
    (he : E.card ≤ 2) : H.card-1 ≤ (regularStarts (k-3) E).card + 6 := by
  have := regularStarts_card_four (L := k-3) he
  omega


private lemma adjacent_mem_win {k q u t x : ℕ} (hu : u ≤ t) (ht : t+2 ≤ u+q)
    (hx : x ∈ E142Sublinear.block k t) :
    x ∈ win k u q ∧ x+k ∈ win k u q := by
  have hx' := Finset.mem_Ico.mp hx
  rw [Nat.succ_mul] at hx'
  have hl := Nat.mul_le_mul_right k hu
  have hr := Nat.mul_le_mul_right k ht
  rw [Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.mul_comm q k] at hr
  simpa only [win, Finset.mem_Ico] using (show
    (u*k+1 ≤ x ∧ x < u*k+1+k*q) ∧
    (u*k+1 ≤ x+k ∧ x+k < u*k+1+k*q) by omega)

theorem adjacent_pair_windows {k q L N t x : ℕ} {E H : Finset ℕ}
    (hk : 0 < k) (hq : 2 ≤ q) (hqL : q ≤ L) (hL : L*k ≤ N) (hd : q ∣ k)
    (HH : E142Sublinear.Hits k N H)
    (hone : ∀ u < L, u ∉ E → (H ∩ E142Sublinear.block k u).card = 1)
    (ht : t+1 < L) (htE : t ∉ E) (hx : x ∈ H ∩ E142Sublinear.block k t) (hy : x+k ∈ H) :
    (x ∈ win k (L-q) q ∧ x+k ∈ win k (L-q) q) ∨
      ∃ e ∈ E, e < L ∧ x ∈ win k (e+1-q) q ∧ x+k ∈ win k (e+1-q) q := by
  have hxb := (Finset.mem_inter.mp hx).2
  by_cases htq : L ≤ t+q
  · exact Or.inl (adjacent_mem_win (by omega) (by omega) hxb)
  by_cases he : ∃ e ∈ E, t ≤ e ∧ e < t+q
  · obtain ⟨e, hE, hte, heq⟩ := he
    have hne : t ≠ e := fun h => htE (h ▸ hE)
    exact Or.inr ⟨e, hE, by omega, adjacent_mem_win (by omega) (by omega) hxb⟩
  have hcard := E142Sublinear.window_card_of_singletons (H := H) (k := k) (t := t) (d := q)
    (fun j hj => hone (t+j) (by omega) (fun h => he ⟨t+j, h, by omega, by omega⟩))
  have hlen := Nat.mul_le_mul_right k (show t+q ≤ L by omega)
  rw [Nat.add_mul, Nat.mul_comm q k] at hlen
  have hinj := E142Sublinear.window_mod_injective hk (by omega : 0 < q)
    (by omega : 1 ≤ t*k+1) (by omega : t*k+1+k*q ≤ N+1)
    (fun a ha he => HH a q ha (by omega) he) hcard
  have hpair := adjacent_mem_win (k := k) (q := q) (u := t) (by omega) (by omega) hxb
  have hxy : x = x+k := hinj (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hpair.1⟩)
    (Finset.mem_inter.mpr ⟨hy, hpair.2⟩) (by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd])
  omega


def coll (k q : ℕ) (H : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (H ∩ win k t q).filter (fun x => x+k ∈ H ∩ win k t q)

def exceptional (k q L : ℕ) (H E : Finset ℕ) : Finset ℕ :=
  coll k q H (L-q) ∪ E.biUnion (fun e => coll k q H (e+1-q))

theorem coll_card_le_two {k q N L t : ℕ} {H : Finset ℕ}
    (hk : 0 < k) (hd : q ∣ k) (hN : L*k ≤ N) (hH : H.card ≤ L+2)
    (hits : E142Sublinear.Hits k N H) (ht : t+q ≤ L) :
    (coll k q H t).card ≤ 2 := by
  have eqW : H ∩ win k t q = E142Sublinear.W H k t q := by
    ext x
    simp only [E142Sublinear.W, win, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico,
      Nat.add_mul]
    rw [Nat.mul_comm q k]
    constructor <;> rintro ⟨hx, hlo, hhi⟩ <;> exact ⟨hx, by omega, by omega⟩
  have hpair := E142Sublinear.pair_multiple_card_add_residue_card_le (H ∩ win k t q) hk hd
  change (coll k q H t).card + ((H ∩ win k t q).image (fun x => x%q)).card ≤
    (H ∩ win k t q).card at hpair
  rw [eqW] at hpair
  obtain ⟨hu, hl⟩ := E142Sublinear.window_occupancy hk hN hH hits ht
  omega

theorem exceptional_card_le_six {k q N L : ℕ} {H E : Finset ℕ}
    (hk : 0 < k) (hd : q ∣ k) (hN : L*k ≤ N) (hH : H.card ≤ L+2)
    (hits : E142Sublinear.Hits k N H) (hq : q ≤ L)
    (he : E ⊆ Finset.range L) (hE : E.card ≤ 2) :
    (exceptional k q L H E).card ≤ 6 := by
  have hwindow (t : ℕ) (ht : t+q ≤ L) : (coll k q H t).card ≤ 2 :=
    coll_card_le_two hk hd hN hH hits ht
  have hend := hwindow (L-q) (by omega)
  have hmid (e : ℕ) (hem : e ∈ E) : (coll k q H (e+1-q)).card ≤ 2 := by
    have := Finset.mem_range.mp (he hem)
    apply hwindow
    omega
  have hbound := Finset.card_biUnion_le_card_mul E (fun e => coll k q H (e+1-q)) 2 hmid
  have htotal := Finset.card_union_le (coll k q H (L-q)) (E.biUnion (fun e => coll k q H (e+1-q)))
  unfold exceptional
  omega


/-- At most twelve consecutive gaps have either of the two largest possible lengths. -/
theorem uniform_large_gap_count {k N : ℕ} (hk : 9 ≤ k) (ho : k%2=1)
    (hcomposite : ¬ k.Prime) (hN : (k-3)*k ≤ N)
    (H : Finset ℕ) (hb : H ⊆ Finset.Icc 1 N) (hc : H.card = k-1) (HH : Hits k N H) :
    ((Finset.range (k-2)).filter (fun i => k-2 < gap H i)).card ≤ 12 := by
  classical
  let L := k-3
  let q := k.minFac
  have hq : 2 ≤ q := (Nat.minFac_prime (show k ≠ 1 by omega)).two_le
  have qfits : q ≤ L := by
    have hs : q^2 ≤ k := Nat.minFac_sq_le_self (by omega) hcomposite
    have hprod := Nat.mul_le_mul_right q hq
    change q ≤ k-3
    nlinarith [Nat.sub_add_cancel (show 3≤k by omega)]
  let E := (Finset.range L).filter fun t => 1 < (H ∩ block k t).card
  let G := regularStarts L E
  let X := exceptional k q L H E
  let A := (Finset.range (k-2)).filter (fun i => k-2 < gap H i)
  have occupied (t : ℕ) (ht : t<L) : (H ∩ block k t).Nonempty := by
    have he := Nat.mul_le_mul_right k (show t+1 ≤ L by omega)
    rw [Nat.succ_mul] at he
    change L*k ≤ N at hN
    obtain ⟨i,hi,hx⟩ := HH (t*k+1) 1 (by omega) (by omega) (by omega)
    refine ⟨t*k+1+i*1, Finset.mem_inter.mpr ⟨hx, Finset.mem_Ico.mpr ?_⟩⟩
    rw [Nat.succ_mul]
    omega
  have hE : E.card ≤ 2 := heavy_block_count (by omega) H hc occupied
  have monoBlock (t : ℕ) (ht : t<L) (htE : t∉E) : (H ∩ block k t).card = 1 := by
    have := Finset.card_pos.mpr (occupied t ht)
    by_contra! hn
    exact htE (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by omega⟩)
  have hsize : H.card ≤ L+2 := by dsimp [L]; omega
  have hX : X.card ≤ 6 := exceptional_card_le_six (by omega) (Nat.minFac_dvd _) hN hsize HH
    qfits (Finset.filter_subset _ _) hE
  have hdef : k-2 ≤ G.card+6 := by
    have := regularStarts_card L E
    change k-2 ≤ (regularStarts (k-3) E).card+6
    dsimp [L] at this
    omega
  let f (t : ℕ) : ℕ := if ht : t<L then (occupied t ht).choose else 0
  have hf (t : ℕ) (ht : t<L) : f t ∈ H ∩ block k t := by
    simpa [f, ht] using (occupied t ht).choose_spec
  have gt (t : ℕ) (ht : t∈G) := mem_regularStarts.mp ht
  have finj : Set.InjOn f (↑G : Set ℕ) := by
    intro t ht u hu he
    have ht' := (gt t ht).1
    have hu' := (gt u hu).1
    exact different_blocks (Finset.mem_inter.mp (hf t (by omega))).2
      (he.symm ▸ (Finset.mem_inter.mp (hf u (by omega))).2)
  let Z := G.filter (fun t => f t∈X)
  have hZ : Z.card ≤ 6 := by
    apply le_trans ?_ hX
    apply Finset.card_le_card_of_injOn f
    · intro t ht
      exact (Finset.mem_filter.mp ht).2
    · exact finj.mono (Finset.filter_subset _ _)
  have pick (t : ℕ) (ht : t<L) := exists_index (Finset.mem_inter.mp (hf t ht)).1
  let idx (t : ℕ) := if ht : t<L then (pick t ht).choose else 0
  have hi (t : ℕ) (ht : t<L) : idx t < H.card ∧ point H (idx t) = f t := by
    simpa [idx, ht] using (pick t ht).choose_spec
  have hrange (t : ℕ) (ht : t∈G) : idx t < k-2 := by
    have ht' := (gt t ht).1
    have hleft := hi t (by omega)
    have hright := hi (t+1) ht'
    have ha := Finset.mem_Ico.mp (Finset.mem_inter.mp (hf t (by omega))).2
    have hb' := Finset.mem_Ico.mp (Finset.mem_inter.mp (hf (t+1) ht')).2
    have hlt : point H (idx t) < point H (idx (t+1)) := by omega
    have hidx : idx t < idx (t+1) := by
      by_contra! hn
      rcases hn.eq_or_lt with he | he
      · rw [he] at hlt
        omega
      · exact (point_strict (B:=H) he hleft.1).not_gt hlt
    omega
  have safe : (G \ Z).card ≤ (Finset.range (k-2) \ A).card := by
    apply Finset.card_le_card_of_injOn idx
    · intro t ht
      obtain ⟨htG,htZ⟩ := Finset.mem_sdiff.mp ht
      have htT := gt t htG
      have ht' := htT.1
      have hx := hf t (by omega)
      have hidx := hi t (by omega)
      have hir := hrange t htG
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hir,?_⟩
      intro ha
      have hl := (Finset.mem_filter.mp ha).2
      have hr := gap_le_of_hits (by omega : 2≤k) hb HH (i:=idx t) (by omega)
      have hpos : point H (idx t) < point H (idx t+1) :=
        point_strict (B:=H) (Nat.lt_succ_self _) (by omega)
      have hm := point_mem (B:=H) (i:=idx t+1) (by omega)
      unfold gap at hl hr
      rcases (by omega : point H (idx t+1)=f t+k ∨ point H (idx t+1)=f t+(k-1)) with he | he
      · have hy : f t+k∈H := he ▸ hm
        have loc := adjacent_pair_windows (by omega) hq qfits hN (Nat.minFac_dvd k) HH monoBlock
          ht' htT.2.1 hx hy
        apply htZ (Finset.mem_filter.mpr ⟨htG,?_⟩)
        rcases loc with ⟨h1,h2⟩ | ⟨e,eE,_,h1,h2⟩
        · apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,h1⟩,
            Finset.mem_inter.mpr ⟨hy,h2⟩⟩
        · apply Finset.mem_union_right
          apply Finset.mem_biUnion.mpr
          exact ⟨e,eE,Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,h1⟩,
            Finset.mem_inter.mpr ⟨hy,h2⟩⟩⟩
      · have hsingle (j : ℕ) (hj : j<2) : (H ∩ block k (t+j)).card = 1 := by
          interval_cases j
          · simpa using monoBlock t (by omega) htT.2.1
          · exact monoBlock (t+1) ht' htT.2.2
        have hend : (t+2)*k ≤ N := (Nat.mul_le_mul_right k (show t+2≤L by omega)).trans hN
        exact forbid_jump (by omega) le_rfl hend HH hsingle hx (by omega) (by omega)
          (by omega : 2 ∣ k-1) (he ▸ hm)
    · intro t ht u hu he
      have htG := (Finset.mem_sdiff.mp ht).1
      have huG := (Finset.mem_sdiff.mp hu).1
      have ht' := (gt t htG).1
      have hu' := (gt u huG).1
      apply finj htG huG
      rw [← (hi t (by omega)).2, ← (hi u (by omega)).2, he]
  have hfull := Finset.card_sdiff_add_card_eq_card (show Z ⊆ G from Finset.filter_subset _ _)
  have hfull' := Finset.card_sdiff_add_card_eq_card
    (show A ⊆ Finset.range (k-2) from Finset.filter_subset _ _)
  rw [Finset.card_range] at hfull'
  change A.card ≤ 12
  omega


end E142Uniform

namespace E142Sublinear

/-- Each admissible distance in the middle interval occurs at most six times.
All the occurrences of inadmissible distances are charged to the single budget `Z`. -/
theorem sparse_cover_offset_bound {k N x u L Z : ℕ} {B : Finset ℕ}
    (ok : ℕ → Prop) [DecidablePred ok] (hk : 5 ≤ k) (hx : x ≤ k-2)
    (hu : 3 ≤ u) (hut : 2*u ≤ k-3) (hN : (k-3)*k+x+2 ≤ N)
    (hB : B ⊆ Finset.Icc 1 N) (hcard : B.card=k-1) (H : Hits k N B)
    (hlarge : ((Finset.range (k-2)).filter (fun i => k-2 < gap B i)).card ≤ L)
    (hbad : ((Finset.range (k-2)).filter (fun i => ¬ ok (gap B i))).card ≤ Z) :
    x ≤ 1+L+Z+6*((Finset.Ico (k-u) ((k-u)+u)).filter ok).card+3*k/(u+1) := by
  have hlo : (k-3)*k ≤ N := by omega
  apply sparse_deficit_count (gap B) ok hk hu (by omega) _ hlarge (main_step_capacity hk hx hN hcard H)
    hbad _ (gapDeficit_budget hk hB hcard H hlo)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact gap_le_of_hits (by omega) hB H (by omega)
  · intro s hs hsu
    have hstep : 0 < k-s := by omega
    have hcount := (gap_card_le_pair_card B hstep).trans (two_window_pair_capacity
      (by omega : 0 < k) hstep (by omega : k-s ≤ k-3) (by omega) (by omega) hlo hB (by omega) H)
    rwa [hcard, show k-1-1=k-2 by omega] at hcount

/-- For fixed `L` and positive density target `η`, the additive constant is independent
of the cover, of `k`, of the offset, and of the choice of the cutoff `u`. -/
theorem sparse_cover_epsilon (L : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ {k N x u : ℕ} {B : Finset ℕ}, 5 ≤ k → x ≤ k-2 → 3 ≤ u →
      2*u ≤ k-3 → (k-3)*k+x+2 ≤ N → B ⊆ Finset.Icc 1 N → B.card=k-1 → Hits k N B →
      ((Finset.range (k-2)).filter (fun i => k-2 < gap B i)).card ≤ L →
      (x : ℝ) ≤ C+6*η*(u:ℝ)+(3*k/(u+1) : ℕ) := by
  obtain ⟨M,_,hM⟩ := E142Sieve.exists_sparse_coprime_intervals hη 2
  let Q := primorial M
  refine ⟨(1+L+(3*M+2) : ℕ) + 6*(Q.totient : ℝ), ?_⟩
  intro k N x u B hk hx hu hut hN hB hcard H hlarge
  let A := ((Finset.Ico (k-u) ((k-u)+u)).filter (fun t => Q.Coprime t)).card
  have hz := noncoprime_gap_count (M := M) hk (by omega : (k-3)*k ≤ N) B hB hcard H
  have bound : x ≤ 1+L+(3*M+2)+6*A+3*k/(u+1) :=
    sparse_cover_offset_bound (fun t => Q.Coprime t) hk hx hu hut hN hB hcard H hlarge hz
  have hreal : (x : ℝ) ≤ (1+L+(3*M+2) : ℕ)+6*(A:ℝ)+(3*k/(u+1) : ℕ) := by exact_mod_cast bound
  have hA : (A : ℝ) ≤ η*(u:ℝ)+(Q.totient : ℝ) := hM (k-u) u
  linarith

/-- Uniform form for odd composite lengths. The constant depends only on `η`. -/
theorem sparse_composite_epsilon {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ {k N x u : ℕ} {B : Finset ℕ}, 9 ≤ k → k%2 = 1 → ¬k.Prime →
      x ≤ k-2 → 3 ≤ u → 2*u ≤ k-3 → (k-3)*k+x+2 ≤ N →
      B ⊆ Finset.Icc 1 N → B.card=k-1 → Hits k N B →
      (x : ℝ) ≤ C+6*η*(u:ℝ)+(3*k/(u+1) : ℕ) := by
  obtain ⟨C,hC⟩ := sparse_cover_epsilon 12 hη
  refine ⟨C, ?_⟩
  intro k N x u B hk ho hn hx hu hut hN hB hcard H
  exact hC (by omega) hx hu hut hN hB hcard H
    (E142Uniform.uniform_large_gap_count hk ho hn (by omega) B hB hcard H)

/-- Explicit finite form for a chosen prime cutoff, retaining the coefficient
that controls the number of possible gap sizes. -/
theorem primorial_cover_offset_bound (M : ℕ) {k N x u : ℕ} {B : Finset ℕ}
    (hk : 9 ≤ k) (ho : k%2=1) (hn : ¬k.Prime) (hx : x ≤ k-2) (hu : 3 ≤ u)
    (hut : 2*u ≤ k-3) (hN : (k-3)*k+x+2 ≤ N) (hB : B ⊆ Finset.Icc 1 N)
    (hcard : B.card=k-1) (H : Hits k N B) :
    x ≤ 15+3*M+6*((u/(primorial M)+1)*(primorial M).totient)+3*k/(u+1) := by
  have hlo : (k-3)*k ≤ N := by omega
  have hbad := noncoprime_gap_count (M := M) (by omega) hlo B hB hcard H
  have hlarge := E142Uniform.uniform_large_gap_count hk ho hn hlo B hB hcard H
  have h := sparse_cover_offset_bound (fun t => (primorial M).Coprime t) (by omega) hx hu hut hN hB
    hcard H hlarge hbad
  have cnt := E142Sieve.coprime_interval_le (k-u) u (primorial_pos M)
  omega

end E142Sublinear

namespace E142Sieve

private theorem square_upper {k t : ℕ} (ht : t = Nat.sqrt k) (hpos : 0 < t) :
    k ≤ 4*t*t := by
  calc
    k ≤ (t+1)*(t+1) := (show k < (t+1)*(t+1) from ht ▸ Nat.lt_succ_sqrt k).le
    _ ≤ (2*t)*(2*t) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4*t*t := by ring

theorem scale_nat_bounds {A k t : ℕ} (hA : 1 ≤ A) (ht : t = Nat.sqrt k)
    (hlarge : 2*A+6 ≤ t) :
    3 ≤ A*t ∧ A*t ≤ (k-3)/2 ∧ A*(3*k/(A*t+1)) ≤ 12*t := by
  have hpos : 0 < t := by omega
  have hAt : t ≤ A*t := by simpa using Nat.mul_le_mul_right t hA
  refine ⟨by omega, ?_, ?_⟩
  · have hlow := Nat.mul_le_mul_right t hlarge
    have hsq : t*t ≤ k := ht ▸ Nat.sqrt_le k
    have hroom : A*t*2+3 ≤ k := by nlinarith only [hlow, hsq, hlarge]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  · apply Nat.le_of_mul_le_mul_right _ hpos
    have hd := Nat.div_mul_le_self (3*k) (A*t+1)
    nlinarith only [hd, square_upper ht hpos, Nat.zero_le (3*k/(A*t+1))]

theorem scale_real_div_bound {A k t : ℕ} (hA : 1 ≤ A) (ht : t = Nat.sqrt k)
    (hlarge : 2*A+6 ≤ t) :
    3*(k : ℝ)/((A*t+1 : ℕ) : ℝ) ≤ (12/(A : ℝ))*(t : ℝ) := by
  have hAR : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hupper : (k : ℝ) ≤ 4*t*t := by exact_mod_cast square_upper ht (by omega)
  push_cast
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hAR]
  nlinarith only [mul_le_mul_of_nonneg_right hupper hAR.le, show 0 ≤ (t : ℝ) by positivity]

end E142Sieve

namespace E142Sieve

open Filter

/-- A positive integer scale large enough for the reciprocal-scale contribution. -/
theorem exists_epsilon_scale {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ, 1 ≤ A ∧ 12 ≤ (ε / 3) * (A : ℝ) := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨A, hA⟩ := exists_nat_ge (12 / (ε / 3))
  refine ⟨A + 1, by omega, ?_⟩
  have hb := (div_le_iff₀ he3).mp hA
  push_cast
  nlinarith

/-- At scale A, this density spends one third of epsilon on a window of length 6A. -/
theorem epsilon_density_budget {ε : ℝ} (he : 0 < ε) {A : ℕ} (hA : 1 ≤ A) :
    0 < ε / (18 * (A : ℝ)) ∧
      ε / (18 * (A : ℝ)) * (6 * (A : ℝ)) = ε / 3 := by
  have ha : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  exact ⟨by positivity, by field_simp; ring⟩

/-- Any fixed additive error is eventually bounded by a third-epsilon multiple
of the integer square root. -/
theorem eventually_const_le_scaled_nat_sqrt {ε : ℝ} (he : 0 < ε) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C + 1 ≤ (ε / 3) * (Nat.sqrt k : ℝ) := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨B, hB⟩ := exists_nat_ge ((C + 1) / (ε / 3))
  filter_upwards [eventually_ge_atTop (B * B)] with k hk
  have hs : (B : ℝ) ≤ (Nat.sqrt k : ℝ) := by exact_mod_cast (Nat.le_sqrt.mpr hk)
  calc
    C + 1 ≤ (B : ℝ) * (ε / 3) := (div_le_iff₀ he3).mp hB
    _ = (ε / 3) * (B : ℝ) := mul_comm _ _
    _ ≤ (ε / 3) * (Nat.sqrt k : ℝ) := mul_le_mul_of_nonneg_left hs he3.le

end E142Sieve

namespace E142Sieve

open Filter Asymptotics

/-- Arbitrarily small sieve coefficients give a little-o bound for the error.
All constants may depend on the chosen density. -/
theorem small_error_of_sieve {F : Filter ℕ} (hF : F ≤ atTop) (E : ℕ → ℕ)
    (sieve : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ k in F, ∀ U : ℕ, 3 ≤ U → U ≤ (k-3)/2 →
      (E k : ℝ) ≤ C + 6*η*(U:ℝ) + ((3*k/(U+1) : ℕ):ℝ)) :
    (fun k : ℕ => (E k : ℝ)) =o[F] (fun k : ℕ => Real.sqrt (k:ℝ)) := by
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨A, hA, hrate⟩ := exists_epsilon_scale hε
  let η := ε / (18*(A:ℝ))
  obtain ⟨hη, hbudget⟩ := epsilon_density_budget hε hA
  obtain ⟨C, hC⟩ := sieve η hη
  have hlarge : ∀ᶠ k : ℕ in F, 2*A+6 ≤ k.sqrt := by
    filter_upwards [hF (eventually_ge_atTop ((2*A+6)*(2*A+6)))] with k hk
    exact Nat.le_sqrt.mpr hk
  filter_upwards [hC, hlarge, hF (eventually_const_le_scaled_nat_sqrt hε C)] with k hgood hroot hconst
  let t := k.sqrt
  let tail := 3*k/(A*t+1)
  obtain ⟨hu, hu', htail⟩ := scale_nat_bounds hA rfl hroot
  have htotal := hgood (A*t) hu hu'
  have hcoef : 6*η*((A*t:ℕ):ℝ) = (ε/3)*(t:ℝ) := calc
    _ = (η*(6*(A:ℝ)))*(t:ℝ) := by push_cast; ring
    _ = _ := by rw [show η*(6*(A:ℝ)) = ε/3 from hbudget]
  have hApos : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by omega)
  have htail' : (tail:ℝ) ≤ (ε/3)*(t:ℝ) := by
    apply (mul_le_mul_iff_right₀ hApos).mp
    have hnat : (A:ℝ)*(tail:ℝ) ≤ 12*(t:ℝ) := by exact_mod_cast htail
    calc
      (A:ℝ)*(tail:ℝ) ≤ 12*(t:ℝ) := hnat
      _ ≤ ((ε/3)*(A:ℝ))*(t:ℝ) := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)
      _ = _ := by ring
  change C+1 ≤ (ε/3)*(t:ℝ) at hconst
  change (E k : ℝ) ≤ C + 6*η*((A*t:ℕ):ℝ) + (tail:ℝ) at htotal
  rw [hcoef] at htotal
  have hsum : (E k:ℝ) ≤ ε*(t:ℝ) := by linarith only [htotal, hconst, htail']
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] using
    hsum.trans (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt hε.le)

/-- A threshold excess that is at most one beyond a covered offset has the
same little-o estimate as the offsets themselves. -/
theorem threshold_small_sqrt_of_cover {F : Filter ℕ} (hF : F ≤ atTop)
    (E : ℕ → ℕ) (cover : ℕ → ℕ → Prop)
    (prev : ∀ᶠ k in F, E k ≤ 1 ∨ ∃ x : ℕ, E k ≤ x+1 ∧ 1 ≤ x ∧ x ≤ k-2 ∧ cover k x)
    (sieve : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ k in F, ∀ x : ℕ,
      1 ≤ x → x ≤ k-2 → cover k x → ∀ U : ℕ, 3 ≤ U → U ≤ (k-3)/2 →
      (x:ℝ) ≤ C + 6*η*(U:ℝ) + ((3*k/(U+1):ℕ):ℝ)) :
    (fun k : ℕ => (E k : ℝ)) =o[F] (fun k : ℕ => Real.sqrt (k:ℝ)) := by
  apply small_error_of_sieve hF
  intro η hη
  obtain ⟨C, hC⟩ := sieve η hη
  refine ⟨max C 0 + 1, ?_⟩
  filter_upwards [prev, hC] with k hprev hbound
  intro U hlo hhi
  rcases hprev with hsmall | ⟨x, hex, hx, hx', hc⟩
  · have hE : (E k:ℝ) ≤ 1 := by exact_mod_cast hsmall
    have hlin : 0 ≤ 6*η*(U:ℝ) := by positivity
    linarith only [hE, hlin, le_max_right C 0, Nat.cast_nonneg (α := ℝ) (3*k/(U+1))]
  · have hE : (E k:ℝ) ≤ (x:ℝ)+1 := by exact_mod_cast hex
    linarith only [hE, hbound x hx hx' hc U hlo hhi, le_max_left C 0]

/-- In particular it suffices to establish coverage at the last integer
before the threshold whenever the threshold excess exceeds one. -/
theorem threshold_small_sqrt_of_last_cover {F : Filter ℕ} (hF : F ≤ atTop)
    (E : ℕ → ℕ) (cover : ℕ → ℕ → Prop)
    (prev : ∀ᶠ k in F, 1 < E k → E k-1 ≤ k-2 ∧ cover k (E k-1))
    (sieve : ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ k in F, ∀ x : ℕ,
      1 ≤ x → x ≤ k-2 → cover k x → ∀ U : ℕ, 3 ≤ U → U ≤ (k-3)/2 →
      (x:ℝ) ≤ C + 6*η*(U:ℝ) + ((3*k/(U+1):ℕ):ℝ)) :
    (fun k : ℕ => (E k : ℝ)) =o[F] (fun k : ℕ => Real.sqrt (k:ℝ)) := by
  apply threshold_small_sqrt_of_cover hF E cover _ sieve
  filter_upwards [prev] with k H
  by_cases h : E k ≤ 1
  · exact Or.inl h
  · obtain ⟨hx, hc⟩ := H (by omega)
    exact Or.inr ⟨E k-1, by omega, by omega, hx, hc⟩

end E142Sieve

namespace E142Sublinear

open Filter Asymptotics

/-- One step below a positive threshold excess there is still a cover of the interval. -/
theorem last_excess_smallCover {k : ℕ} (hk : 169 ≤ k) (ho : k%2=1) (hnp : ¬k.Prime)
    (hE : 1 < w2Diagonal k - diagonalBase k) :
    w2Diagonal k - diagonalBase k - 1 ≤ k-2 ∧
      SmallCover k (diagonalBase k + (w2Diagonal k - diagonalBase k - 1)) := by
  have h := mixedThreshold_le_sqrt hk ho hnp
  rw [← w2Diagonal_eq_mixedThreshold (by omega)] at h
  have hstrip := sqrt_endpoint_in_strip hk
  refine ⟨by omega, ?_⟩
  by_contra hnone
  have hle := (mixedThreshold_le_iff_no_smallCover (by omega : 2 ≤ k)).mpr hnone
  rw [← w2Diagonal_eq_mixedThreshold (by omega)] at hle
  omega

/-- A primorial can be fixed for any density target uniformly over all covered offsets. -/
theorem smallCover_sieve {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ {k x u : ℕ}, 9 ≤ k → k%2=1 → ¬k.Prime → x ≤ k-2 →
      SmallCover k (diagonalBase k + x) → 3 ≤ u → 2*u ≤ k-3 →
        (x:ℝ) ≤ C+6*η*(u:ℝ)+(3*k/(u+1):ℕ) := by
  obtain ⟨C,hC⟩ := sparse_composite_epsilon hη
  refine ⟨C, ?_⟩
  intro k x u hk ho hnp hx hs hu hut
  obtain ⟨B,hB,hcard,H⟩ := hs
  have hbase := diagonalBase_eq (by omega : 3 ≤ k)
  have hlong := length_le_diagonalBase (by omega : 5 ≤ k)
  obtain ⟨T,hT,hsize,hhit⟩ := pad_cover (by omega) hB hcard H
  exact hC hk ho hnp hx hu hut (by omega) hT hsize hhit

/-- The positive part of the error is little-o of √k for all odd composite k. -/
theorem w2Diagonal_pos_error_littleO_sqrt :
    let F := atTop ⊓ Filter.principal {k : ℕ | k%2=1 ∧ ¬k.Prime}
    (fun k : ℕ => ((w2Diagonal k - diagonalBase k : ℕ):ℝ))
      =o[F] (fun k : ℕ => Real.sqrt (k:ℝ)) := by
  dsimp only
  apply E142Sieve.threshold_small_sqrt_of_last_cover inf_le_left
    (fun k => w2Diagonal k-diagonalBase k) (fun k x => SmallCover k (diagonalBase k+x))
  · rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 169] with k hk hindex
    exact last_excess_smallCover hk hindex.1 hindex.2
  · intro η hη
    obtain ⟨C,hC⟩ := smallCover_sieve hη
    refine ⟨C, ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 9] with k hk hindex
    intro x _ hx H u hu hut
    exact hC hk hindex.1 hindex.2 hx H hu (by omega)

/-- Prime-neighbor lengths are eventually odd. -/
theorem prime_neighbor_filter_le :
    atTop ⊓ Filter.principal {k : ℕ | (k-2).Prime ∧ ¬k.Prime} ≤
      atTop ⊓ Filter.principal {k : ℕ | k%2=1 ∧ ¬k.Prime} := by
  refine le_inf inf_le_left (Filter.le_principal_iff.mpr ?_)
  change ∀ᶠ k : ℕ in atTop ⊓ Filter.principal {k : ℕ | (k-2).Prime ∧ ¬k.Prime}, k%2=1 ∧ ¬k.Prime
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 5] with k hk hindex
  obtain ⟨hp,hnp⟩ := hindex
  exact ⟨by rcases hp.eq_two_or_odd with h | h <;> omega, hnp⟩

/-- The established lower construction identifies the truncated and signed errors eventually. -/
theorem prime_neighbor_signed_eq :
    let F := atTop ⊓ Filter.principal {k : ℕ | (k-2).Prime ∧ ¬k.Prime}
    (fun k : ℕ => ((w2Diagonal k - diagonalBase k : ℕ):ℝ)) =ᶠ[F]
      (fun k : ℕ => (w2Diagonal k : ℝ) - (diagonalBase k : ℝ)) := by
  dsimp only
  rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 5] with k hk hindex
  obtain ⟨hp,_⟩ := hindex
  have low := prime_threshold_lower hp
  rw [show k-2+2=k by omega, show k-2+1=k-1 by omega, ← w2Diagonal_eq_mixedThreshold (by omega)] at low
  exact Nat.cast_sub (by unfold diagonalBase; omega)

/-- On the subfamily `k−2` prime and `k` composite, the signed real error is `o(√k)`. -/
theorem prime_w2_error_littleO_sqrt :
    let F := atTop ⊓ Filter.principal {k : ℕ | (k-2).Prime ∧ ¬k.Prime}
    (fun k : ℕ => (w2Diagonal k : ℝ) - (diagonalBase k : ℝ))
      =o[F] (fun k : ℕ => Real.sqrt (k:ℝ)) :=
  (w2Diagonal_pos_error_littleO_sqrt.mono prime_neighbor_filter_le).congr'
    prime_neighbor_signed_eq Filter.EventuallyEq.rfl

/-- There are arbitrarily large prime `p` for which `p+2` is composite. -/
theorem unbounded_prime_neighbors (n : ℕ) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ ¬(p+2).Prime := by
  obtain ⟨p,hp,hgt,hmod⟩ := Nat.exists_prime_gt_modEq_one (n+3) (by decide : 3 ≠ 0)
  refine ⟨p,by omega,hp,?_⟩
  intro hnext
  change p%3=1%3 at hmod
  have hd : 3 ∣ p+2 := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hnext.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

end E142Sublinear

/- # Counting multiples in a translated interval -/

namespace E142LargeSieve

theorem interval_multiples_card (a U d : ℕ) :
    ((Finset.Ioc a (a+U)).filter (fun n => d ∣ n)).card = (a+U)/d - a/d := by
  let pref (b : ℕ) := (Finset.Ioc 0 b).filter (fun n => d ∣ n)
  have hsub : pref a ⊆ pref (a+U) := by
    intro n hn
    obtain ⟨hn', hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hn'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpos, by omega⟩, hdvd⟩
  have he : (Finset.Ioc a (a+U)).filter (fun n => d ∣ n) = pref (a+U) \ pref a := by
    ext n
    by_cases hdvd : d ∣ n
    · simp [pref, hdvd]
      omega
    · simp [pref, hdvd]
  rw [he, Finset.card_sdiff_of_subset hsub]
  simp only [pref, Nat.Ioc_filter_dvd_card_eq_div]

/-- The count differs from interval length divided by the modulus by at most one. -/
theorem interval_multiples_error (a U d : ℕ) :
    |(((Finset.Ioc a (a+U)).filter (fun n => d ∣ n)).card : ℝ) - (U : ℝ)/d| ≤ 1 := by
  rw [interval_multiples_card]
  rcases d with _ | d
  · simp
  have hd : 0 < d+1 := by omega
  have hdR : 0 < ((d+1 : ℕ) : ℝ) := by exact_mod_cast hd
  have bounds (n : ℕ) : ((n/(d+1) : ℕ) : ℝ) ≤ (n : ℝ)/((d+1 : ℕ) : ℝ) ∧
      (n : ℝ)/((d+1 : ℕ) : ℝ) ≤ ((n/(d+1) : ℕ) : ℝ) + 1 := by
    refine ⟨Nat.cast_div_le, (div_le_iff₀ hdR).mpr ?_⟩
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/(d+1)))).le
  rw [Nat.cast_sub (Nat.div_le_div_right (show a ≤ a+U by omega)), abs_le]
  have ha := bounds a
  have hb := bounds (a+U)
  rw [Nat.cast_add, add_div] at hb
  constructor <;> linarith

end E142LargeSieve

/- # The Selberg sieve on a translated interval -/

namespace E142LargeSieve

open Finset

/-- Sift an interval with unit weights using every prime up to `z`. -/
noncomputable def intervalSieve (a U z : ℕ) : BoundingSieve where
  support := Ioc a (a+U)
  prodPrimes := primorial z
  prodPrimes_squarefree := squarefree_primorial z
  weights := fun _ => 1
  weights_nonneg _ := by norm_num
  totalMass := U
  nu := ⟨fun d => (d : ℝ)⁻¹, by simp⟩
  nu_mult := by
    constructor
    · simp
    · intro m n _
      simp [mul_comm]
  nu_pos_of_prime p hp _ := by
    change 0 < (p : ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp _ := by
    change (p : ℝ)⁻¹ < 1
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem intervalSieve_rem_le_one (a U z d : ℕ) : |(intervalSieve a U z).rem d| ≤ 1 := by
  change |(∑ n ∈ Ioc a (a+U), if d ∣ n then (1 : ℝ) else 0) - (d : ℝ)⁻¹*U| ≤ 1
  simpa only [sum_boole, div_eq_mul_inv, mul_comm] using interval_multiples_error a U d

theorem intervalSieve_siftedSum (a U z : ℕ) :
    (intervalSieve a U z).siftedSum =
      (((Ioc a (a+U)).filter (fun n => (primorial z).Coprime n)).card : ℝ) :=
  sum_boole _ _

theorem intervalSieve_selbergTerms (a U z d : ℕ) :
    (intervalSieve a U z).selbergTerms d = (d.totient : ℝ)⁻¹ := by
  rw [BoundingSieve.selbergTerms_apply]
  change (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = _
  have hphi : (d.totient : ℝ) = d * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors d)
  rw [hphi, mul_inv, prod_inv_distrib]

end E142LargeSieve

/- # A harmonic lower bound for the Selberg sieve denominator -/

namespace E142LargeSieve

open Finset UniqueFactorizationMonoid

private noncomputable def reciprocal : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' _ _ := by simp [mul_comm]

private theorem reciprocal_euler_product (r : ℕ) :
    HasSum (fun n : Nat.factoredNumbers r.primeFactors => ((n.val : ℕ) : ℝ)⁻¹)
      (∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) := by
  have hp {p : ℕ} (h : p.Prime) : ‖reciprocal p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := reciprocal) hp r.primeFactors).2
  have hfilter : r.primeFactors.filter Nat.Prime = r.primeFactors :=
    filter_eq_self.mpr (fun _ => Nat.prime_of_mem_primeFactors)
  simpa only [hfilter, reciprocal, MonoidHom.coe_mk, OneHom.coe_mk] using H

/-- The mass of every finite set of positive integers with radical r is at most 1/φ(r). -/
theorem reciprocal_sum_le_inv_totient_of_radical {r : ℕ} (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≠ 0 ∧ radical n = r) :
    ∑ n ∈ S, (n : ℝ)⁻¹ ≤ (r.totient : ℝ)⁻¹ := by
  classical
  have hd (n : S) : r ∣ n.val := (hS n n.property).2 ▸ radical_dvd_self
  have hmul (n : S) : r * (n.val / r) = n.val := Nat.mul_div_cancel' (hd n)
  let q (n : S) : Nat.factoredNumbers r.primeFactors :=
    ⟨n.val / r, by
      apply Nat.mem_factoredNumbers_of_primeFactors_subset
      · intro hz
        exact (hS n n.property).1 (by simpa [hz] using (hmul n).symm)
      · have he : r.primeFactors = n.val.primeFactors := by
          rw [← (hS n n.property).2, Nat.primeFactors_radical]
        rw [he]
        exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (hd n)) (hS n n.property).1⟩
  have hq : Function.Injective q := by
    intro a b he
    apply Subtype.ext
    exact ((hmul a).symm.trans (congrArg (fun i : Nat.factoredNumbers r.primeFactors => r*i.val) he)).trans (hmul b)
  have heuler := reciprocal_euler_product r
  have hsum := heuler.summable.sum_le_tsum (univ.image q) (fun _ _ => by positivity)
  rw [heuler.tsum_eq, sum_image (fun _ _ _ _ h => hq h)] at hsum
  have hphi : (r.totient : ℝ) = r * ∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors r)
  calc
    ∑ n ∈ S, (n : ℝ)⁻¹ = ∑ n : S, ((n.val : ℕ) : ℝ)⁻¹ := (sum_attach S _).symm
    _ = (r : ℝ)⁻¹ * ∑ n : S, (((q n).val : ℕ) : ℝ)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      have he : (r : ℝ) * ((q n).val : ℝ) = (n.val : ℝ) := by exact_mod_cast hmul n
      rw [← he, mul_inv]
    _ ≤ (r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (r.totient : ℝ)⁻¹ := by rw [hphi, mul_inv, prod_inv_distrib]

/-- Grouping the ordinary harmonic sum by radical gives the Selberg denominator bound. -/
theorem harmonic_le_squarefree_totient (z : ℕ) :
    ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ ≤
      ∑ r ∈ (Icc 1 z).filter Squarefree, (r.totient : ℝ)⁻¹ := by
  classical
  have hmap (n : ℕ) (hn : n ∈ Icc 1 z) : radical n ∈ (Icc 1 z).filter Squarefree := by
    have hn' := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.radical_pos _, (Nat.radical_le_self_iff.mpr (by omega)).trans hn'.2⟩,
      squarefree_radical⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro r _
  apply reciprocal_sum_le_inv_totient_of_radical
  intro n hn
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  exact ⟨Nat.ne_of_gt (mem_Icc.mp hn).1, he⟩

/-- The Selberg denominator grows at least logarithmically. -/
theorem log_add_one_le_squarefree_totient (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ r ∈ (Icc 1 z).filter Squarefree, (r.totient : ℝ)⁻¹ := by
  apply le_trans _ (harmonic_le_squarefree_totient z)
  simpa only [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] using log_add_one_le_harmonic z

end E142LargeSieve

namespace E142LargeSieve

open Finset
open scoped ArithmeticFunction.Moebius

/-- The finite normalizing sum in Selberg's upper-bound sieve. -/
noncomputable def selbergDen (F : Finset ℕ) : ℝ :=
  ∑ r ∈ F, (r.totient : ℝ)⁻¹

/-- The weight at d, obtained by summing over its multiples in the sieve set. -/
noncomputable def selbergWeight (F : Finset ℕ) (d : ℕ) : ℝ :=
  (d : ℝ) / selbergDen F *
    ∑ r ∈ F.filter (d ∣ ·), (μ r : ℝ) * (μ (r / d) : ℝ) / (r.totient : ℝ)

theorem selbergDen_pos {F : Finset ℕ} (hne : F.Nonempty)
    (hpos : ∀ r ∈ F, 0 < r) : 0 < selbergDen F := by
  apply Finset.sum_pos
  · intro r hr
    exact inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (hpos r hr))
  · exact hne

theorem selbergWeight_one {F : Finset ℕ} (hsq : ∀ r ∈ F, Squarefree r)
    (hD : 0 < selbergDen F) : selbergWeight F 1 = 1 := by
  have hsum : (∑ r ∈ F, (μ r : ℝ) * (μ r : ℝ) / (r.totient : ℝ)) = selbergDen F := by
    apply Finset.sum_congr rfl
    intro r hr
    have h : (μ r : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hsq r hr)
    rw [← sq, h, one_div]
  simp [selbergWeight, hsum, hD.ne']

theorem selbergWeight_eq_zero_of_lt {F : Finset ℕ} {d z : ℕ}
    (hF : ∀ r ∈ F, 0 < r ∧ r ≤ z) (hd : z < d) : selbergWeight F d = 0 := by
  have he : F.filter (d ∣ ·) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro r hr hdiv
    exact (not_le_of_gt hd) ((Nat.le_of_dvd (hF r hr).1 hdiv).trans (hF r hr).2)
  simp [selbergWeight, he]

theorem abs_selbergWeight_le {F : Finset ℕ} (hD : 0 < selbergDen F) (d : ℕ) :
    |selbergWeight F d| ≤ (d : ℝ) := by
  have hmu (r : ℕ) : |(μ r : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
  have hsum :
      |∑ r ∈ F.filter (d ∣ ·), (μ r : ℝ) * (μ (r / d) : ℝ) / (r.totient : ℝ)| ≤
      selbergDen F := by
    calc
      _ ≤ ∑ r ∈ F.filter (d ∣ ·),
          |(μ r : ℝ) * (μ (r / d) : ℝ) / (r.totient : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ F.filter (d ∣ ·), (r.totient : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro r _
        rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg r.totient : 0 ≤ (r.totient : ℝ)), ← one_div]
        exact div_le_div_of_nonneg_right
          (by simpa using mul_le_mul (hmu r) (hmu (r / d)) (abs_nonneg _) zero_le_one)
          (Nat.cast_nonneg _)
      _ ≤ selbergDen F := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  rw [selbergWeight, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hD.le)]
  calc
    _ ≤ (d : ℝ) / selbergDen F * selbergDen F :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg (Nat.cast_nonneg _) hD.le)
    _ = _ := div_mul_cancel₀ _ hD.ne'

end E142LargeSieve

/- # Möbius cancellation on an interval of divisors -/

namespace E142LargeSieve

open Finset ArithmeticFunction

theorem moebius_divisor_interval {n r : ℕ} (hr : 0 < r) (hn : n ∣ r) :
    (∑ d ∈ r.divisors.filter (fun d => n ∣ d), moebius (r/d)) =
      (if n = r then (1 : ℤ) else 0) := by
  obtain ⟨c, rfl⟩ := hn
  have hn0 : 0 < n := Nat.pos_of_mul_pos_right hr
  have hc0 : 0 < c := Nat.pos_of_mul_pos_left hr
  have hset : (n*c).divisors.filter (fun d => n ∣ d) =
      c.divisors.image (fun a => n*a) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hd, -⟩, a, rfl⟩
      exact ⟨a, ⟨(mul_dvd_mul_iff_left hn0.ne').mp hd, hc0.ne'⟩, rfl⟩
    · rintro ⟨a, ⟨ha, -⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left n ha, hr.ne'⟩, dvd_mul_right _ _⟩
  rw [hset, Finset.sum_image (by intro a ha b hb he; exact Nat.eq_of_mul_eq_mul_left hn0 he)]
  simp only [Nat.mul_div_mul_left _ _ hn0]
  rw [Nat.sum_div_divisors, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have he : n = n*c ↔ c = 1 := by
    constructor
    · intro h
      apply Nat.eq_of_mul_eq_mul_left hn0
      simpa using h.symm
    · rintro rfl
      simp
  simp only [he]

theorem moebius_divisor_interval_real {n r : ℕ} (hr : 0 < r) (hn : n ∣ r) :
    (∑ d ∈ r.divisors.filter (fun d => n ∣ d), (moebius (r/d) : ℝ)) =
      (if n = r then (1 : ℝ) else 0) := by
  simpa only [Int.cast_sum, apply_ite, Int.cast_one, Int.cast_zero] using
    congrArg (fun z : ℤ => (z : ℝ)) (moebius_divisor_interval hr hn)

end E142LargeSieve

/- # The finite set of squarefree sieve indices -/

namespace E142LargeSieve

open Finset

/-- The squarefree positive integers up to the sieve cutoff. -/
def sieveSet (z : ℕ) : Finset ℕ := (Icc 1 z).filter Squarefree

theorem mem_sieveSet_iff_dvd {r z : ℕ} :
    r ∈ sieveSet z ↔ r ∣ primorial z ∧ r ≤ z := by
  constructor
  · intro hr
    obtain ⟨hI, hs⟩ := mem_filter.mp hr
    have hrz := (mem_Icc.mp hI).2
    exact ⟨hs.dvd_primorial.trans (primorial_dvd_primorial hrz), hrz⟩
  · rintro ⟨hr, hrz⟩
    have hs := (squarefree_primorial z).squarefree_of_dvd hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero, hrz⟩, hs⟩

theorem sieveSet_subset_divisors_primorial (z : ℕ) :
    sieveSet z ⊆ (primorial z).divisors :=
  fun _ hr => Nat.mem_divisors.mpr ⟨(mem_sieveSet_iff_dvd.mp hr).1, primorial_ne_zero z⟩

theorem mem_primorial_divisors_of_dvd_sieveSet {d r z : ℕ} (hdr : d ∣ r)
    (hr : r ∈ sieveSet z) : d ∈ (primorial z).divisors :=
  Nat.mem_divisors.mpr ⟨hdr.trans (mem_sieveSet_iff_dvd.mp hr).1, primorial_ne_zero z⟩

theorem sieveSet_eq_filter_divisors (z : ℕ) :
    sieveSet z = (primorial z).divisors.filter (· ≤ z) := by
  ext r
  simp only [mem_sieveSet_iff_dvd, mem_filter, Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.1, primorial_ne_zero z⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem sieveSet_selbergDen_pos {z : ℕ} (hz : 1 ≤ z) : 0 < selbergDen (sieveSet z) := by
  apply selbergDen_pos
  · exact ⟨1, mem_sieveSet_iff_dvd.mpr ⟨one_dvd _, hz⟩⟩
  · exact fun r hr => (mem_Icc.mp (mem_filter.mp hr).1).1

end E142LargeSieve

/-
Copyright (c) 2024 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The divisor reindexing below adapts the argument in Mathlib.NumberTheory.SelbergSieve.
-/

open Finset
open BoundingSieve

namespace E142LargeSieve

theorem sum_lambdaSquared (n : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ n.divisors, lambdaSquared w d) = (∑ d ∈ n.divisors, w d)^2 := by
  unfold lambdaSquared
  calc
    _ = ∑ d ∈ n.divisors, ∑ a ∈ n.divisors, ∑ b ∈ n.divisors,
        if d = Nat.lcm a b then w a * w b else 0 := by
      congr! 1 with d hd
      rw [Nat.mem_divisors] at hd
      have h (a b : ℕ) : (a ∣ d ∧ b ∣ d ∧ d = Nat.lcm a b) = (d = Nat.lcm a b) := by
        simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
      simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ite_sum_zero,
        ← ite_and, h]
    _ = _ := by
      rw [sum_comm]
      simp_rw [sq, mul_sum, sum_mul]
      congr! 1 with a ha
      rw [sum_comm]
      congr! 1 with b hb
      rw [sum_ite_eq_of_mem', mul_comm]
      rw [Nat.mem_divisors, Nat.lcm_dvd_iff]
      exact ⟨⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩,
        (Nat.mem_divisors.mp ha).2⟩

theorem abs_lambdaSquared_le (w : ℕ → ℝ) (d : ℕ) :
    |lambdaSquared w d| ≤ lambdaSquared (fun i ↦ |w i|) d := by
  unfold lambdaSquared
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  split_ifs <;> simp [abs_mul]

theorem errSum_le_fourth (s : BoundingSieve) (w : ℕ → ℝ) (z : ℕ)
    (herr : ∀ d, |s.rem d| ≤ 1) (hsupp : ∀ d, z < d → w d = 0)
    (hbound : ∀ d, |w d| ≤ d) :
    s.errSum (lambdaSquared w) ≤ (z + 1 : ℝ)^4 := by
  have hsum : (∑ d ∈ s.prodPrimes.divisors, |w d|) ≤ (z + 1 : ℝ)^2 := by
    let F := s.prodPrimes.divisors.filter (fun d ↦ d ≤ z)
    have heq : (∑ d ∈ s.prodPrimes.divisors, |w d|) = ∑ d ∈ F, |w d| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hnot
      have : z < d := by simpa [F, hd] using hnot
      simp [hsupp d this]
    rw [heq]
    calc
      _ ≤ ∑ _d ∈ F, ((z:ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdz := (Finset.mem_filter.mp hd).2
        have hd' : (d:ℝ) ≤ z := by exact_mod_cast hdz
        linarith [hbound d]
      _ = F.card * ((z:ℝ)+1) := by simp; ring
      _ ≤ _ := by
        have hcard : F.card ≤ z+1 := by
          calc
            _ ≤ (Finset.range (z+1)).card := Finset.card_le_card fun i hi ↦
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
            _ = _ := Finset.card_range _
        have hcard' : (F.card:ℝ) ≤ (z:ℝ)+1 := by exact_mod_cast hcard
        rw [sq]
        gcongr
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, lambdaSquared (fun i ↦ |w i|) d := by
      apply Finset.sum_le_sum
      intro d hd
      calc
        _ ≤ |lambdaSquared w d| * 1 := by gcongr; exact herr d
        _ ≤ _ := by simpa using abs_lambdaSquared_le w d
    _ = _ := sum_lambdaSquared _ _
    _ ≤ _ := by
      calc
        _ ≤ ((z + 1 : ℝ)^2)^2 := by gcongr
        _ = _ := by ring

end E142LargeSieve

open Finset
open scoped ArithmeticFunction.Moebius

namespace E142LargeSieve

private theorem sum_dvd_moebius (P l r : ℕ) (hr : r ∈ P.divisors) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ r then (μ (r/d) : ℝ) else 0) =
      (if l = r then 1 else 0) := by
  have hP : P ≠ 0 := (Nat.mem_divisors.mp hr).2
  have hr0 : 0 < r := Nat.pos_of_mem_divisors hr
  by_cases hlr : l ∣ r
  · have he : P.divisors.filter (fun d ↦ l ∣ d ∧ d ∣ r) =
        r.divisors.filter (fun d ↦ l ∣ d) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hd, hdr⟩
        exact ⟨⟨hdr, hr0.ne'⟩, hd⟩
      · rintro ⟨⟨hdr, _⟩, hd⟩
        exact ⟨⟨hdr.trans (Nat.mem_divisors.mp hr).1, hP⟩, hd, hdr⟩
    rw [← Finset.sum_filter, he]
    exact moebius_divisor_interval_real hr0 hlr
  · have hne : l ≠ r := fun e ↦ hlr (e ▸ dvd_rfl)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro d _
    exact if_neg (fun h ↦ hlr (h.1.trans h.2))

theorem selbergWeight_diagonal (F : Finset ℕ) (P l : ℕ)
    (hF : F ⊆ P.divisors) (_hP : P ≠ 0) :
    (∑ d ∈ P.divisors, if l ∣ d then (d:ℝ)⁻¹ * selbergWeight F d else 0) =
      (if l ∈ F then (μ l : ℝ) / (l.totient:ℝ) / selbergDen F else 0) := by
  let T : ℕ → ℝ := fun r ↦ (μ r : ℝ) / (r.totient:ℝ) / selbergDen F
  have hterm (d : ℕ) (hd : d ∈ P.divisors) :
      (if l ∣ d then (d:ℝ)⁻¹ * selbergWeight F d else 0) =
        ∑ r ∈ F, if l ∣ d ∧ d ∣ r then T r * (μ (r/d) : ℝ) else 0 := by
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    by_cases hld : l ∣ d
    · simp only [hld, if_true, true_and, selbergWeight, Finset.sum_filter]
      rw [← mul_assoc, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> simp [T]
      ring
    · simp [hld]
  calc
    _ = ∑ d ∈ P.divisors, ∑ r ∈ F,
        if l ∣ d ∧ d ∣ r then T r * (μ (r/d) : ℝ) else 0 := Finset.sum_congr rfl hterm
    _ = ∑ r ∈ F, T r *
        (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ r then (μ (r/d) : ℝ) else 0) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_ite, mul_zero]
    _ = ∑ r ∈ F, if l = r then T r else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [sum_dvd_moebius P l r (hF hr)]
      split_ifs <;> simp
    _ = _ := by simp [T]

end E142LargeSieve

/- The diagonal Selberg quadratic form for an interval has reciprocal normalizing mass. -/

namespace E142LargeSieve

open Finset
open scoped ArithmeticFunction.Moebius

theorem intervalSieve_mainSum_of_diagonal (a U z : ℕ) (F : Finset ℕ)
    (hF : F ⊆ (primorial z).divisors) (hsq : ∀ r ∈ F, Squarefree r)
    (hD : 0 < selbergDen F)
    (hdiag : ∀ l, (∑ d ∈ (primorial z).divisors,
      if l ∣ d then (d : ℝ)⁻¹ * selbergWeight F d else 0) =
        if l ∈ F then (μ l : ℝ) / (l.totient : ℝ) / selbergDen F else 0) :
    (intervalSieve a U z).mainSum (BoundingSieve.lambdaSquared (selbergWeight F)) =
      (selbergDen F)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  change (∑ l ∈ (primorial z).divisors, ((intervalSieve a U z).selbergTerms l)⁻¹ *
    (∑ d ∈ (primorial z).divisors, if l ∣ d then (d : ℝ)⁻¹ * selbergWeight F d else 0)^2) = _
  simp_rw [intervalSieve_selbergTerms, inv_inv, hdiag]
  calc
    _ = ∑ l ∈ (primorial z).divisors,
        if l ∈ F then (l.totient : ℝ)⁻¹ / (selbergDen F)^2 else 0 := by
      apply sum_congr rfl
      intro l hl
      split_ifs with hm
      · have hμ : (μ l : ℝ)^2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hsq l hm)
        have hφ : (l.totient : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hl)).ne'
        rw [div_pow, div_pow, hμ]
        field_simp [hφ, hD.ne']
      · simp
    _ = (selbergDen F)⁻¹ := by
      have hf : (primorial z).divisors.filter (· ∈ F) = F := by
        ext l
        exact mem_filter.trans ⟨And.right, fun h => ⟨hF h, h⟩⟩
      rw [← sum_filter, hf, ← sum_div]
      change selbergDen F / (selbergDen F)^2 = _
      field_simp [hD.ne']

end E142LargeSieve

/- # Uniform upper bound for rough integers in a translated interval -/

namespace E142LargeSieve

open Finset

theorem intervalSieve_mainSum (a U z : ℕ) (hz : 1 ≤ z) :
    (intervalSieve a U z).mainSum (BoundingSieve.lambdaSquared (selbergWeight (sieveSet z))) =
      (selbergDen (sieveSet z))⁻¹ := by
  have hsub := sieveSet_subset_divisors_primorial z
  apply intervalSieve_mainSum_of_diagonal a U z _ hsub (fun _ hr => (mem_filter.mp hr).2)
    (sieveSet_selbergDen_pos hz)
  intro l
  exact selbergWeight_diagonal _ _ l hsub (primorial_ne_zero z)

/-- The number of integers in (a,a+U] with no prime factor at most z. -/
theorem rough_interval_bound (a U z : ℕ) (hz : 1 ≤ z) :
    (((Ioc a (a+U)).filter (fun n => (primorial z).Coprime n)).card : ℝ) ≤
      (U : ℝ) / Real.log ((z : ℝ)+1) + ((z : ℝ)+1)^4 := by
  have hlog : 0 < Real.log ((z : ℝ)+1) := Real.log_pos (by exact_mod_cast (show 1 < z+1 by omega))
  have hD : Real.log ((z : ℝ)+1) ≤ selbergDen (sieveSet z) :=
    log_add_one_le_squarefree_totient z
  have hm : selbergWeight (sieveSet z) 1 = 1 :=
    selbergWeight_one (fun _ hr => (mem_filter.mp hr).2) (hlog.trans_le hD)
  have herr := errSum_le_fourth (intervalSieve a U z) (selbergWeight (sieveSet z)) z
    (intervalSieve_rem_le_one a U z)
    (fun _ hd => selbergWeight_eq_zero_of_lt (fun _ hr => mem_Icc.mp (mem_filter.mp hr).1) hd)
    (abs_selbergWeight_le (hlog.trans_le hD))
  have h := (intervalSieve a U z).siftedSum_le_mainSum_errSum_of_upperMoebius _
    (BoundingSieve.upperMoebius_lambdaSquared _ hm)
  rw [intervalSieve_siftedSum, intervalSieve_mainSum a U z hz] at h
  apply h.trans
  apply add_le_add _ herr
  change (U : ℝ) * (selbergDen (sieveSet z))⁻¹ ≤ _
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hlog hD) (Nat.cast_nonneg _)

end E142LargeSieve

/- # An eighth-root cutoff for the translated interval sieve -/

namespace E142LargeSieve

noncomputable def roughCutoff (U : ℕ) : ℕ := ⌊(U : ℝ) ^ (1/8 : ℝ)⌋₊

theorem roughCutoff_pos {U : ℕ} (hU : 1 ≤ U) : 1 ≤ roughCutoff U :=
  Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hU) (by norm_num))

/-- The interval bound and the cost of the cutoff together are at most `42 U / log U`. -/
theorem rough_cutoff_bound (U : ℕ) (hU : 2 ≤ U) :
    (U : ℝ)/Real.log ((roughCutoff U : ℝ)+1) + ((roughCutoff U : ℝ)+1)^4 + roughCutoff U ≤
      42*(U : ℝ)/Real.log U := by
  let v : ℝ := (U : ℝ) ^ (1/8 : ℝ)
  let z := roughCutoff U
  change (U : ℝ)/Real.log ((z : ℝ)+1) + ((z : ℝ)+1)^4 + z ≤ _
  have hU1 : 1 < (U : ℝ) := by exact_mod_cast (show 1 < U by omega)
  have hU0 : 0 ≤ (U : ℝ) := Nat.cast_nonneg _
  have hv : 1 ≤ v := Real.one_le_rpow hU1.le (by norm_num)
  have hv0 : 0 < v := by linarith
  have hz : (z : ℝ) ≤ v := Nat.floor_le hv0.le
  have hnext : v < (z : ℝ)+1 := Nat.lt_floor_add_one v
  have hv8 : v^8 = (U : ℝ) := by
    dsimp only [v]
    rw [← Real.rpow_mul_natCast hU0]
    norm_num
  have hlog : Real.log U = 8*Real.log v := by
    rw [← hv8, Real.log_pow]
    norm_num
  have hlogU : 0 < Real.log U := Real.log_pos hU1
  have hlogz : 0 < Real.log ((z : ℝ)+1) := Real.log_pos (by linarith)
  have hmain : (U : ℝ)/Real.log ((z : ℝ)+1) ≤ 8*U/Real.log U := by
    apply (div_le_div_iff₀ hlogz hlogU).mpr
    have hratio : Real.log U ≤ 8*Real.log ((z : ℝ)+1) := by
      rw [hlog]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hv0 hnext.le) (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left hratio hU0]
  have hlogUp : Real.log U ≤ 2*v^4 := by
    have he := Real.log_le_sub_one_of_pos (pow_pos hv0 4)
    rw [Real.log_pow] at he
    norm_num at he
    linarith
  have hpoly : ((z : ℝ)+1)^4 + z ≤ 17*v^4 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (z : ℝ)+1)
      (by linarith : (z : ℝ)+1 ≤ 2*v) 4
    have hv4 : v ≤ v^4 := by simpa using pow_le_pow_right₀ hv (show 1 ≤ 4 by decide)
    nlinarith only [hpow, hz, hv4]
  have htail : ((z : ℝ)+1)^4 + z ≤ 34*(U : ℝ)/Real.log U := by
    apply (le_div_iff₀ hlogU).mpr
    calc
      _ ≤ (17*v^4)*(2*v^4) := mul_le_mul hpoly hlogUp hlogU.le (by positivity)
      _ = 34*(U : ℝ) := by rw [← hv8]; ring
  calc
    _ ≤ 8*(U : ℝ)/Real.log U + 34*(U : ℝ)/Real.log U := by linarith only [hmain, htail]
    _ = _ := by ring

/-- Uniformly in the starting point, the sieve count plus the cutoff obey the same bound. -/
theorem rough_card_add_cutoff_le
    (H : ∀ a U z : ℕ, 1 ≤ z →
      (((Finset.Ioc a (a+U)).filter (fun n => (primorial z).Coprime n)).card : ℝ) ≤
        (U : ℝ)/Real.log ((z : ℝ)+1) + ((z : ℝ)+1)^4)
    (a U : ℕ) (hU : 2 ≤ U) :
    (((Finset.Ioc a (a+U)).filter (fun n => (primorial (roughCutoff U)).Coprime n)).card : ℝ) +
      roughCutoff U ≤ 42*(U : ℝ)/Real.log U :=
  (add_le_add (H a U (roughCutoff U) (roughCutoff_pos (U := U) (by omega))) le_rfl).trans
    (rough_cutoff_bound U hU)

/-- Weighted uniform interval estimate for the small-prime and rough cases. -/
theorem rough_cutoff_card_bound (a U : ℕ) (hU : 2 ≤ U) :
    3*(roughCutoff U : ℝ) +
      6*(((Finset.Ioc a (a+U)).filter (fun n => (primorial (roughCutoff U)).Coprime n)).card : ℝ) ≤
      252*(U : ℝ)/Real.log U := by
  have h := rough_card_add_cutoff_le rough_interval_bound a U hU
  have hs := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6)
  have he : 6*(42*(U : ℝ)/Real.log U) = 252*U/Real.log U := by ring
  rw [he] at hs
  linarith only [hs, Nat.cast_nonneg (α := ℝ) (roughCutoff U)]

theorem eventually_rough_cutoff_card_bound :
    ∀ᶠ U : ℕ in Filter.atTop, ∀ a : ℕ,
      3*(roughCutoff U : ℝ) +
        6*(((Finset.Ioc a (a+U)).filter (fun n => (primorial (roughCutoff U)).Coprime n)).card : ℝ) ≤
        252*(U : ℝ)/Real.log U :=
  Filter.eventually_atTop.mpr ⟨2, fun U hU a => rough_cutoff_card_bound a U hU⟩

end E142LargeSieve

namespace E142LargeSieve
open Filter

/-- At the integer cutoff near √(k log k), both terms in the finite gap estimate
are bounded on the scale √(k/log k). -/
theorem eventually_log_trial : ∀ᶠ k : ℕ in atTop,
    ∃ u : ℕ, 3 ≤ u ∧ 2*u ≤ k-3 ∧
      15 + 252*((u:ℝ)+1)/Real.log ((u:ℝ)+1) + 3*(k:ℝ)/((u:ℝ)+1)
        ≤ 1020 * Real.sqrt ((k:ℝ)/Real.log k) := by
  have hnat : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1
  have hlarge := ((tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp hnat).eventually_ge_atTop 8
  filter_upwards [hlog,hlarge,eventually_ge_atTop 169] with k hL hq hk
  let L := Real.log (k:ℝ)
  let R := Real.sqrt ((k:ℝ)/L)
  let q := (k:ℝ)^(1/4:ℝ)
  change 1 ≤ L at hL
  change 8 ≤ q at hq
  have hLp : 0 < L := by linarith
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hq4 : q^4 = (k:ℝ) := by
    rw [show q^4 = q^(4:ℝ) by norm_num, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  have hLq : L ≤ q^2 := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg (α:=ℝ) k) (by norm_num : (0:ℝ)<1/4)
    change L ≤ q/(1/4) at h
    nlinarith only [h, hq, sq_nonneg (q-4)]
  have hqR : q ≤ R := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hLp).mpr
    calc q^2*L ≤ q^2*q^2 := mul_le_mul_of_nonneg_left hLq (sq_nonneg q)
         _ = _ := by nlinarith only [hq4]
  have hR : 8 ≤ R := hq.trans hqR
  have he : R^2*L = (k:ℝ) := by
    change (Real.sqrt ((k:ℝ)/L))^2 * L = _
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hLp.ne']
  let u := ⌊R*L⌋₊
  have hul : (u:ℝ) ≤ R*L := Nat.floor_le (mul_nonneg hR0 hLp.le)
  have huf : R*L < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have h8 : 8*(u:ℝ) ≤ k := calc
    _ ≤ R*(R*L) := mul_le_mul hR hul (Nat.cast_nonneg _) hR0
    _ = _ := by nlinarith only [he]
  have hN : 8*u ≤ k := by exact_mod_cast h8
  have h3 : (3:ℝ) ≤ u := by nlinarith only [huf,hR,mul_le_mul_of_nonneg_left hL hR0]
  refine ⟨u, by exact_mod_cast h3, by omega, ?_⟩
  have hroot : Real.sqrt (k:ℝ) ≤ R*L := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg hR0 hLp.le, ?_⟩
    calc
      (k:ℝ) = R^2*L := he.symm
      _ ≤ (R^2 * L)*L := le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hLp.le) hL
      _ = _ := by ring
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hlogu : L/2 ≤ Real.log ((u:ℝ)+1) := by
    have h := Real.log_le_log (Real.sqrt_pos.2 hkp) (hroot.trans huf.le)
    simpa [L,Real.log_sqrt hkp.le] using h
  have hlogp : 0 < Real.log ((u:ℝ)+1) := by linarith only [hlogu,hLp]
  have hshort : ((u:ℝ)+1)/Real.log ((u:ℝ)+1) ≤ 4*R := by
    apply (div_le_iff₀ hlogp).mpr
    have ha := mul_le_mul_of_nonneg_left hlogu hR0
    have hb := mul_le_mul hR hL (by norm_num) hR0
    nlinarith only [ha,hb,hul]
  have hlong : 3*(k:ℝ)/((u:ℝ)+1) ≤ 3*R := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left huf.le hR0
    nlinarith only [h,he]
  change _ ≤ 1020*R
  rw [mul_div_assoc 252]
  linarith only [hshort,hlong,hR]

end E142LargeSieve

/- # Applying the translated interval sieve to the missing gap sizes -/

namespace E142Sublinear

theorem cover_of_rough_card {k N x u z : ℕ} {B : Finset ℕ} (hk : 9 ≤ k)
    (ho : k % 2 = 1) (hn : ¬k.Prime) (hx : x ≤ k-2) (hu : 3 ≤ u)
    (hut : 2*u ≤ k-3) (hN : (k-3)*k+x+2 ≤ N) (hb : B ⊆ Finset.Icc 1 N)
    (hcard : B.card = k-1) (H : Hits k N B) :
    (x : ℝ) ≤ 15 + 3*(z : ℝ) +
      6*(((Finset.Ioc (k-u-1) ((k-u-1)+(u+1))).filter (fun n => (primorial z).Coprime n)).card : ℝ) +
      3*(k : ℝ)/((u : ℝ)+1) := by
  let D := (Finset.Ico (k-u) ((k-u)+u)).filter (fun t => (primorial z).Coprime t)
  let A := (Finset.Ioc (k-u-1) ((k-u-1)+(u+1))).filter (fun t => (primorial z).Coprime t)
  have hlo : (k-3)*k ≤ N := by omega
  have hbad := noncoprime_gap_count (M := z) (by omega) hlo B hb hcard H
  have hlarge := E142Uniform.uniform_large_gap_count hk ho hn hlo B hb hcard H
  have hcount := sparse_cover_offset_bound (fun t => (primorial z).Coprime t)
    (by omega) hx hu hut hN hb hcard H hlarge hbad
  have hd : D ⊆ A := by
    intro t ht
    obtain ⟨htI, htC⟩ := Finset.mem_filter.mp ht
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp htI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega), htC⟩
  have hnat : x ≤ 15 + 3*z + 6*A.card + 3*k/(u+1) := by
    change x ≤ 1+12+(3*z+2)+6*D.card+3*k/(u+1) at hcount
    have := Finset.card_le_card hd
    omega
  have hreal : (x : ℝ) ≤ 15 + 3*(z : ℝ) + 6*(A.card : ℝ) + (3*k/(u+1) : ℕ) := by
    exact_mod_cast hnat
  have hdiv : ((3*k/(u+1) : ℕ) : ℝ) ≤ 3*(k : ℝ)/((u : ℝ)+1) := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := 3*k) (n := u+1))
  exact hreal.trans (add_le_add_right hdiv _)

theorem cover_selberg {k N x u : ℕ} {B : Finset ℕ} (hk : 9 ≤ k)
    (ho : k % 2 = 1) (hn : ¬k.Prime) (hx : x ≤ k-2) (hu : 3 ≤ u)
    (hut : 2*u ≤ k-3) (hN : (k-3)*k+x+2 ≤ N) (hb : B ⊆ Finset.Icc 1 N)
    (hcard : B.card = k-1) (H : Hits k N B) :
    (x : ℝ) ≤ 15 + 252*((u : ℝ)+1)/Real.log ((u : ℝ)+1) + 3*(k : ℝ)/((u : ℝ)+1) := by
  let z := E142LargeSieve.roughCutoff (u+1)
  have hcover := cover_of_rough_card (z := z) hk ho hn hx hu hut hN hb hcard H
  have hrough := E142LargeSieve.rough_cutoff_card_bound (k-u-1) (u+1) (by omega)
  push_cast at hrough
  dsimp only [z] at hcover
  linarith only [hcover, hrough]

theorem smallCover_selberg {k x u : ℕ} (hk : 9 ≤ k) (ho : k%2=1) (hn : ¬k.Prime)
    (hx : x ≤ k-2) (H : SmallCover k (diagonalBase k+x)) (hu : 3 ≤ u) (hut : 2*u ≤ k-3) :
    (x : ℝ) ≤ 15 + 252*((u : ℝ)+1)/Real.log ((u : ℝ)+1) + 3*(k : ℝ)/((u : ℝ)+1) := by
  obtain ⟨B, hb, hc, hhit⟩ := H
  have hbase := diagonalBase_eq (by omega : 3 ≤ k)
  have hlong := length_le_diagonalBase (by omega : 5 ≤ k)
  obtain ⟨T, ht, hcard, hh⟩ := pad_cover (by omega) hb hc hhit
  exact cover_selberg hk ho hn hx hu hut (by omega) ht hcard hh

end E142Sublinear

/- # A logarithmic saving for the diagonal mixed van der Waerden number -/

open Asymptotics Filter
namespace E142Sublinear

/-- On odd composite lengths, the positive excess is eventually at most
1021 times the square root of the length divided by its logarithm. -/
theorem w2Diagonal_eventual_log :
    ∀ᶠ k : ℕ in atTop ⊓ Filter.principal {k : ℕ | k % 2 = 1 ∧ ¬k.Prime},
    ((w2Diagonal k - diagonalBase k : ℕ) : ℝ) ≤
      1021 * Real.sqrt ((k : ℝ) / Real.log k) := by
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 169, E142LargeSieve.eventually_log_trial] with k hk ht hind
  have hk' : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlog := Real.log_pos hk'
  have hscale : 1 ≤ Real.sqrt ((k : ℝ) / Real.log k) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hlog).2
    have h := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hk')
    linarith
  by_cases hE : 1 < w2Diagonal k - diagonalBase k
  · obtain ⟨hx, hcover⟩ := last_excess_smallCover hk hind.1 hind.2 hE
    obtain ⟨u, hu, hut, htrial⟩ := ht
    have hbound := (smallCover_selberg (by omega : 9 ≤ k) hind.1 hind.2 hx hcover hu hut).trans htrial
    have he : ((w2Diagonal k - diagonalBase k - 1 : ℕ) : ℝ) + 1 =
        ((w2Diagonal k - diagonalBase k : ℕ) : ℝ) := by
      exact_mod_cast (by omega :
        w2Diagonal k - diagonalBase k - 1 + 1 = w2Diagonal k - diagonalBase k)
    linarith only [he, hbound, hscale]
  · have hx : ((w2Diagonal k - diagonalBase k : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : w2Diagonal k - diagonalBase k ≤ 1)
    linarith only [hx, hscale]

theorem w2Diagonal_pos_error_bigO_log :
    let F := atTop ⊓ Filter.principal {k : ℕ | k % 2 = 1 ∧ ¬k.Prime}
    (fun k : ℕ => ((w2Diagonal k - diagonalBase k : ℕ) : ℝ)) =O[F]
      (fun k : ℕ => Real.sqrt ((k : ℝ) / Real.log k)) := by
  apply isBigO_iff.mpr
  refine ⟨1021, ?_⟩
  filter_upwards [w2Diagonal_eventual_log] with k hk
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    using hk

/-- The lower construction gives an estimate for the signed error when k−2 is prime. -/
theorem prime_w2_error_bigO_log :
    let F := atTop ⊓ Filter.principal {k : ℕ | (k-2).Prime ∧ ¬k.Prime}
    (fun k : ℕ => (w2Diagonal k : ℝ) - (diagonalBase k : ℝ)) =O[F]
      (fun k : ℕ => Real.sqrt ((k : ℝ) / Real.log k)) :=
  (w2Diagonal_pos_error_bigO_log.mono prime_neighbor_filter_le).congr'
    prime_neighbor_signed_eq Filter.EventuallyEq.rfl

end E142Sublinear

/- # Reindexing a logarithmic error bound by the neighboring prime -/

namespace E142Sublinear

open Filter Asymptotics

private theorem shifted_log_scale :
    (fun p : ℕ => Real.sqrt (((p+2 : ℕ) : ℝ) / Real.log (p+2 : ℕ))) =O[atTop]
      (fun p : ℕ => Real.sqrt ((p : ℝ) / Real.log p)) := by
  apply isBigO_iff.mpr
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with p hp
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Nat.cast_add, Nat.cast_ofNat]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < Real.log p := Real.log_pos (by linarith)
  have hm : Real.log p ≤ Real.log (p + 2 : ℝ) := Real.log_le_log (by linarith) (by linarith)
  calc
    _ ≤ Real.sqrt (4 * ((p : ℝ) / Real.log p)) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ((p : ℝ) + 2) / Real.log p :=
          div_le_div_of_nonneg_left (by positivity) hden hm
        _ ≤ _ := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith) hden.le
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num

theorem prime_index_of_log_bound
    (h : (fun k : ℕ => (w2Diagonal k : ℝ) - (diagonalBase k : ℝ))
      =O[atTop ⊓ Filter.principal {k : ℕ | (k-2).Prime ∧ ¬k.Prime}]
      (fun k : ℕ => Real.sqrt ((k : ℝ) / Real.log k))) :
    let F := atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ ¬(p+2).Prime}
    (fun p : ℕ => (w2Diagonal (p+2) : ℝ) - (p : ℝ) * (p+1)) =O[F]
      (fun p : ℕ => Real.sqrt ((p : ℝ) / Real.log p)) := by
  let F := atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ ¬(p+2).Prime}
  have hshift : Tendsto (fun p : ℕ => p+2) F
      (atTop ⊓ Filter.principal {k : ℕ | (k-2).Prime ∧ ¬k.Prime}) := by
    refine tendsto_inf.mpr ⟨(tendsto_add_atTop_nat 2).mono_left inf_le_left, ?_⟩
    apply tendsto_principal.mpr
    change ∀ᶠ p : ℕ in atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ ¬(p+2).Prime},
      ((p+2)-2).Prime ∧ ¬(p+2).Prime
    rw [Filter.eventually_inf_principal]
    exact Eventually.of_forall (fun p hp => by simpa using hp)
  have he := (h.comp_tendsto hshift).trans
    (shifted_log_scale.mono (show F ≤ atTop from inf_le_left))
  simpa [Function.comp_def, diagonalBase, Nat.add_sub_assoc] using he

end E142Sublinear

/- # The logarithmic error bound in the prime index -/

namespace E142Sublinear

open Asymptotics Filter

/-- The signed error is O(√(p/log p)) along primes p for which p+2 is composite. -/
theorem prime_index_w2_error_bigO_log :
    let F := atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ ¬(p+2).Prime}
    (fun p : ℕ => (w2Diagonal (p+2) : ℝ) - (p : ℝ) * (p+1)) =O[F]
      (fun p : ℕ => Real.sqrt ((p : ℝ) / Real.log p)) :=
  prime_index_of_log_bound prime_w2_error_bigO_log

end E142Sublinear
