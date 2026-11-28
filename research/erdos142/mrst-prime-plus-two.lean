import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
import FormalConjectures.ErdosProblems.«142»
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.Chebyshev

/-!
# The exact diagonal mixed van der Waerden number for primes p ≥ 53 with p+2 composite

Maran, Reddy, Sharma and Tripathi define the diagonal mixed number w₂(k;k) as
the least interval length that forces a monochromatic k-term progression in the
distinguished color or a monochromatic pair in one of the other k−1 colors.
The final theorem `E142MRST.w2Diagonal_prime_plus_two` proves

  w₂(p+2;p+2) = p(p+1)+3

for every prime p ≥ 53 for which p+2 is composite.

The upper bound formalizes the proof by @hrishikeshio, Left to Solve team
note #185028. Its singleton-row argument uses sliding residue windows in the
form of Korsky’s Lemma 2.1. The finite obstruction for the four eligible primes
below 75 is checked by Lean’s kernel on small search trees. For all larger
primes the least common multiple of the ray lengths exceeds the product bound.
The lower-bound construction is Theorem 2.1 (Case I) of Maran, Reddy, Sharma
and Tripathi, *A class of mixed van der Waerden numbers*, Rocky Mountain
Journal of Mathematics 48 (2018), https://doi.org/10.1216/RMJ-2018-48-3-885.
Their Conjecture 4.1 includes the smaller eligible primes as well.
-/

/- Rigidity of the deficits along a singleton run with sliding congruences. -/

namespace E142MRST41

theorem seed_arithmetic {s k r : ℕ} (u : ℕ → ℕ) (hs : 17 ≤ s) (hk : k ≤ 3*s+4)
    (hr : r < 6) (hb : ∀ i < s, 1 ≤ u i ∧ u i ≤ k)
    (hmono : ∀ i, i+1 < s → u (i+1) ≤ u i)
    (hstep : ∀ i, i+1 < s → (u i-u (i+1)) % 6 = r)
    (hslide : ∀ i t, 1 ≤ t → i+t < s → u (i+t) ≡ u i [MOD t]) :
    ∀ i, i+1 < s → u i-u (i+1) = r := by
  let v (i : ℕ) := u i + r*i
  have step (i : ℕ) (hi : i+1 < s) : v (i+1) ≤ v i ∧ v (i+1)%6 = v i%6 := by
    have h₁ := hmono i hi
    have h₂ := hstep i hi
    have h₃ := Nat.mod_le (u i-u (i+1)) 6
    dsimp [v]
    rw [Nat.mul_succ]
    omega
  have span (i d : ℕ) (hd : i+d < s) : v (i+d) ≤ v i ∧ v (i+d)%6 = v i%6 := by
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨hle, hm⟩ := ih (by omega)
      obtain ⟨hle', hm'⟩ := step (i+d) (by omega)
      exact ⟨hle'.trans hle, hm'.trans hm⟩
  have down {i j : ℕ} (hij : i ≤ j) (hj : j < s) : v j ≤ v i := by
    have e : i+(j-i) = j := by omega
    simpa only [e] using (span i (j-i) (by omega)).1
  let t := 6*((s-2)/6)+1
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hfit : t < s := by dsimp [t]; omega
  have hmeet : s-1-t ≤ t := by dsimp [t]; omega
  have hlarge : k < 6*t := by dsimp [t]; omega
  have hcop : Nat.Coprime 6 t := by
    exact ((Nat.coprime_mul_left_add_left 1 6 ((s-2)/6)).mpr (by simp)).symm
  have flat (i : ℕ) (hi : i+t < s) : v (i+t) = v i := by
    obtain ⟨hle, hm⟩ := span i t hi
    have h6 : 6 ∣ v i - v (i+t) := (Nat.modEq_iff_dvd' hle).mp hm
    have hadd : v (i+t) ≡ u (i+t)+r*i [MOD t] := by
      change (u (i+t)+r*(i+t))%t = (u (i+t)+r*i)%t
      simp [Nat.mul_add, ← Nat.add_assoc]
    have hmod : v (i+t) ≡ v i [MOD t] :=
      hadd.trans ((hslide i t ht hi).add_right (r*i))
    have hd := hcop.mul_dvd_of_dvd_of_dvd h6 ((Nat.modEq_iff_dvd' hle).mp hmod)
    by_contra hn
    have hlo := Nat.le_of_dvd (by omega : 0 < v i-v (i+t)) hd
    have hu := (hb i (by omega)).2
    have hmul := Nat.mul_le_mul_left r (show i ≤ i+t by omega)
    dsimp [v] at hlo
    omega
  have hleft : v t = v 0 := by simpa using flat 0 (by simpa using hfit)
  have he : s-1-t+t = s-1 := by omega
  have hright := flat (s-1-t) (by omega)
  rw [he] at hright
  have hmid := down hmeet hfit
  intro i hi
  have hi₁ := down (Nat.zero_le i) (by omega)
  have hi₂ := down (show i+1 ≤ s-1 by omega) (by omega)
  have heq : v i = v (i+1) := by have := (step i hi).1; omega
  dsimp [v] at heq
  rw [Nat.mul_succ] at heq
  omega

end E142MRST41

/- # Finite progression covers and their consecutive gaps -/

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

/- # Few large gaps in a near-minimal cover of a long interval -/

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

/- # Residues in consecutive windows of singleton blocks -/

namespace E142RunRigidity

open E142Sublinear

private theorem singleton_window_residues {k d t N : ℕ} {H : Finset ℕ}
    (hk : 0 < k) (hd : 0 < d) (hN : (t+d)*k ≤ N) (hit : Hits k N H)
    (hone : ∀ j < d, (H ∩ block k (t+j)).card = 1) :
    let W := H ∩ Finset.Ico (t*k+1) ((t+d)*k+1)
    Set.InjOn (fun y : ℕ => y % d) (W : Set ℕ) ∧
      W.image (fun y => y % d) = Finset.range d := by
  let W := H ∩ Finset.Ico (t*k+1) ((t+d)*k+1)
  change Set.InjOn (fun y : ℕ => y % d) (W : Set ℕ) ∧ _
  have he : t*k+1+k*d = (t+d)*k+1 := by ring
  have hcard := window_card_of_singletons hone
  have inj := window_mod_injective hk hd (by omega : 1 ≤ t*k+1) (by omega)
    (fun a ha he' => hit a d ha hd he') hcard
  rw [he] at inj hcard
  refine ⟨inj, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro r hr
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
  · rw [Finset.card_range, Finset.card_image_of_injOn inj, hcard]

/-- In two overlapping windows of `d` singleton blocks, the hole leaving the
window and the hole entering it have the same residue modulo `d`. -/
theorem singleton_window_slide {k d t N a b : ℕ} {H : Finset ℕ}
    (hk : 0 < k) (hd : 0 < d) (hN : (t+d+1)*k ≤ N) (hit : Hits k N H)
    (hone : ∀ j ≤ d, (H ∩ block k (t+j)).card = 1)
    (ha : a ∈ H ∩ block k t) (hb : b ∈ H ∩ block k (t+d)) :
    b ≡ a [MOD d] := by
  have hN₀ : (t+d)*k ≤ N := (Nat.mul_le_mul_right k (Nat.le_succ _)).trans hN
  have hN₁ : (t+1+d)*k ≤ N := by simpa only [Nat.add_right_comm t 1 d] using hN
  obtain ⟨_, himg⟩ := singleton_window_residues hk hd hN₀ hit
    (fun j hj => hone j (by omega))
  have hinj := (singleton_window_residues (t := t+1) hk hd hN₁ hit (by
    intro j hj
    rw [show t+1+j=t+(j+1) by omega]
    exact hone (j+1) (by omega))).1
  obtain ⟨bH, hbB⟩ := Finset.mem_inter.mp hb
  obtain ⟨blo, bhi⟩ := Finset.mem_Ico.mp hbB
  have hr : b%d ∈ Finset.range d := Finset.mem_range.mpr (Nat.mod_lt _ hd)
  rw [← himg] at hr
  obtain ⟨z, hz, hres⟩ := Finset.mem_image.mp hr
  obtain ⟨zH, hzW⟩ := Finset.mem_inter.mp hz
  obtain ⟨zlo, zhi⟩ := Finset.mem_Ico.mp hzW
  have hidx : (t+1)*k ≤ (t+d)*k := Nat.mul_le_mul_right k (by omega)
  have hright : (t+1+d)*k = (t+d+1)*k := by ring
  have zfirst : z < (t+1)*k+1 := by
    by_contra! hlarge
    have hspan := Nat.mul_le_mul_right k (show t+d ≤ t+1+d by omega)
    have hzb : z = b := hinj
      (Finset.mem_inter.mpr ⟨zH, Finset.mem_Ico.mpr (by omega)⟩)
      (Finset.mem_inter.mpr ⟨bH, Finset.mem_Ico.mpr (by omega)⟩) hres
    omega
  have hzfirst : z ∈ H ∩ block k t := Finset.mem_inter.mpr
    ⟨zH, Finset.mem_Ico.mpr ⟨zlo, zfirst⟩⟩
  have h1 : (H ∩ block k t).card = 1 := by simpa using hone 0 (by omega)
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
  rw [hv, Finset.mem_singleton] at hzfirst ha
  change b % d = a % d
  simpa only [hzfirst, ha] using hres.symm

/-- Every pair of blocks at distance `d` inside a singleton run has
congruent holes modulo `d`. Indices of `y` start at the first block. -/
theorem singleton_run_slides {k t n N : ℕ} {H : Finset ℕ} {y : ℕ → ℕ}
    (hk : 0 < k) (hN : (t+n+1)*k ≤ N) (hit : Hits k N H)
    (hone : ∀ j ≤ n, (H ∩ block k (t+j)).card = 1)
    (hy : ∀ j ≤ n, y j ∈ H ∩ block k (t+j)) :
    ∀ i d, 1 ≤ d → i+d ≤ n → y (i+d) ≡ y i [MOD d] := by
  intro i d hd hid
  have hfit := (Nat.mul_le_mul_right k (show t+i+d+1 ≤ t+n+1 by omega)).trans hN
  apply singleton_window_slide hk hd hfit hit
  · intro j hj
    rw [Nat.add_assoc]
    exact hone (i+j) (by omega)
  · exact hy i (by omega)
  · rw [Nat.add_assoc]
    exact hy (i+d) hid

private theorem same_hole_of_singleton {W : Finset ℕ} {a b : ℕ}
    (hW : W.card = 1) (ha : a ∈ W) (hb : b ∈ W) : a = b := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hW
  rw [hv, Finset.mem_singleton] at ha hb
  exact ha.trans hb.symm

/-- A gap between holes in two consecutive singleton blocks is positive and
at most the block length. A larger gap contains an unhit unit-step progression. -/
theorem singleton_run_gap_bounds {k t n N : ℕ} {H : Finset ℕ} {y : ℕ → ℕ}
    (hk : 0 < k) (hN : (t+n+1)*k ≤ N) (hit : Hits k N H)
    (hone : ∀ j ≤ n, (H ∩ block k (t+j)).card = 1)
    (hy : ∀ j ≤ n, y j ∈ H ∩ block k (t+j)) {i : ℕ} (hi : i < n) :
    y i < y (i+1) ∧ y (i+1) - y i ≤ k := by
  have hleft := hy i hi.le
  have hright := hy (i+1) hi
  have hl := Finset.mem_Ico.mp (Finset.mem_inter.mp hleft).2
  have hr := Finset.mem_Ico.mp (Finset.mem_inter.mp hright).2
  have id₁ : t + (i+1) = t+i+1 := by omega
  rw [id₁] at hr
  refine ⟨by omega, ?_⟩
  by_contra! hgap
  have hfit := (Nat.mul_le_mul_right k (show t+i+1+1 ≤ t+n+1 by omega)).trans hN
  obtain ⟨j, hj, hjH⟩ := hit (y i+1) 1 (by omega) (by omega) (by omega)
  by_cases hmid : y i+1+j*1 < (t+i+1)*k+1
  · have hpoint : y i+1+j*1 ∈ H ∩ block k (t+i) :=
      Finset.mem_inter.mpr ⟨hjH, Finset.mem_Ico.mpr (by omega)⟩
    have he := same_hole_of_singleton (hone i hi.le) hpoint hleft
    omega
  · have hpoint : y i+1+j*1 ∈ H ∩ block k (t+(i+1)) := by
      refine Finset.mem_inter.mpr ⟨hjH, Finset.mem_Ico.mpr ?_⟩
      rw [id₁]
      omega
    have he := same_hole_of_singleton (hone (i+1) hi) hpoint hright
    omega

end E142RunRigidity

/- # Shared windows for uniform bounds on two large gaps -/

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

/- Coordinate form of the singleton-seed argument of @hrishikeshio, team note #185028. -/

namespace E142MRST41

open E142Sublinear E142RunRigidity

theorem spacing_of_residues {k t s N : ℕ} {H : Finset ℕ} {y : ℕ → ℕ}
    (hs : 17 ≤ s) (hk : k ≤ 3*s+4) (hpos : 0 < k) (hnp : ¬k.Prime)
    (hq2 : 2 ≤ k.minFac) (hN : (t+s)*k ≤ N) (hit : Hits k N H)
    (hone : ∀ i < s, (H ∩ block k (t+i)).card=1) (hy : ∀ i < s, y i ∈ H ∩ block k (t+i)) :
    (∃ r : ℕ, (r=0 ∨ r=2 ∨ r=4) ∧ ∀ i, i+1 < s → (k-(y (i+1)-y i))%6=r) →
    ∀ i < s, y i = y 0 + i*(k-2) := by
  intro residues
  let u (i : ℕ) := y i - (t+i)*k
  have loc (i : ℕ) (hi : i < s) : 1 ≤ u i ∧ u i ≤ k ∧ (t+i)*k + u i = y i := by
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp (hy i hi)).2
    rw [Nat.succ_mul] at hr
    dsimp [u]
    omega
  have hrN : (t+(s-1)+1)*k ≤ N := by simpa only [show t+(s-1)+1=t+s by omega] using hN
  have gstep (i : ℕ) (hi : i+1 < s) : y i < y (i+1) ∧ y (i+1)-y i ≤ k :=
    singleton_run_gap_bounds hpos hrN hit (fun j hj => hone j (by omega))
      (fun j hj => hy j (by omega)) (by omega)
  have delta (i : ℕ) (hi : i+1 < s) :
      u (i+1) ≤ u i ∧ u i-u (i+1) = k-(y (i+1)-y i) := by
    obtain ⟨_,_,h⟩ := loc i (by omega)
    obtain ⟨_,_,h'⟩ := loc (i+1) hi
    obtain ⟨h₁,h₂⟩ := gstep i hi
    have hrow : (t+(i+1))*k = (t+i)*k+k := by ring
    omega
  have slides := singleton_run_slides hpos hrN hit (fun j hj => hone j (by omega))
    (fun j hj => hy j (by omega))
  have uslide (i d : ℕ) (hd : 1 ≤ d) (hfit : i+d < s) : u (i+d) ≡ u i [MOD d] := by
    apply Nat.ModEq.add_left_cancel' ((t+i)*k)
    have h := slides i d hd (by omega)
    rw [← (loc i (by omega)).2.2, ← (loc (i+d) hfit).2.2] at h
    have hshift : (t+(i+d))*k+u (i+d) = (t+i)*k+u (i+d)+d*k := by ring
    rw [hshift] at h
    exact (show (t+i)*k+u (i+d) ≡ (t+i)*k+u (i+d)+d*k [MOD d] by
      change _ % d = _ % d
      simp [Nat.add_mod]).trans h
  obtain ⟨r,hr,hmod⟩ := residues
  have hd := seed_arithmetic u hs hk (by omega : r < 6) (fun i hi => ⟨(loc i hi).1,(loc i hi).2.1⟩)
    (fun i hi => (delta i hi).1) (fun i hi => by rw [(delta i hi).2]; exact hmod i hi) uslide
  have gap (i : ℕ) (hi : i+1 < s) : y (i+1) = y i + (k-r) := by
    have h := hd i hi
    have h' := (delta i hi).2
    obtain ⟨hlt,hle⟩ := gstep i hi
    omega
  have htelescope (j : ℕ) (hj : j < s) : u j+j*r=u 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hd j hj
      have h' := (delta j hj).1
      rw [Nat.succ_mul]
      have := ih (by omega)
      omega
  have hr2 : r=2 := by
    rcases hr with h0 | h2 | h4
    · have hsq := Nat.minFac_sq_le_self hpos hnp
      have hsqr : k.minFac*k.minFac ≤ k := by simpa only [pow_two] using hsq
      have hqs : k.minFac ≤ s := by
        by_contra! h
        have hmul := Nat.mul_le_mul (by omega : 4 ≤ k.minFac) (by omega : s+1 ≤ k.minFac)
        omega
      have hf := (Nat.mul_le_mul_right k (by omega : t+k.minFac ≤ t+s)).trans hN
      have hm := E142Uniform.forbid_jump hpos hq2 hf hit (fun j hj => hone j (by omega))
        (by simpa using hy 0 (by omega)) hpos le_rfl (Nat.minFac_dvd k)
      have hg := gap 0 (by omega)
      simp only [h0,Nat.sub_zero,Nat.zero_add] at hg
      exact (hm (hg ▸ (Finset.mem_inter.mp (hy 1 (by omega))).1)).elim
    · exact h2
    · have ht := htelescope (s-1) (by omega)
      have hu0 := (loc 0 (by omega)).2.1
      have hul := (loc (s-1) (by omega)).1
      rw [h4] at ht
      omega
  intro i hi
  induction i with
  | zero => simp
  | succ i ih => rw [gap i hi, ih (by omega), hr2, Nat.succ_mul]; omega

end E142MRST41

/- The two- and three-row tests in @hrishikeshio's seed argument, team note #185028. -/

namespace E142MRST41

open E142Sublinear E142RunRigidity

private theorem three_residues {a b c : ℕ} (hab : a%3 ≠ b%3)
    (hac : a%3 ≠ c%3) (hbc : b%3 ≠ c%3) : a+c ≡ b+b [MOD 3] := by
  have table : ∀ x y z : Fin 3, x.val ≠ y.val → x.val ≠ z.val → y.val ≠ z.val →
      (x.val+z.val)%3=(y.val+y.val)%3 := by decide
  change (a+c)%3=(b+b)%3
  rw [Nat.add_mod,Nat.add_mod b b]
  exact table ⟨a%3,Nat.mod_lt _ (by decide)⟩ ⟨b%3,Nat.mod_lt _ (by decide)⟩
    ⟨c%3,Nat.mod_lt _ (by decide)⟩ hab hac hbc

private theorem window_distinct {k t s N d i a b : ℕ} {H : Finset ℕ} {y : ℕ → ℕ}
    (hk : 0 < k) (hN : (t+s)*k ≤ N) (hit : Hits k N H)
    (hone : ∀ j < s, (H ∩ block k (t+j)).card=1) (hy : ∀ j < s, y j ∈ H ∩ block k (t+j))
    (hfit : i+d ≤ s) (hab : a < b) (hbd : b < d) : y (i+a)%d ≠ y (i+b)%d := by
  have hend := (Nat.mul_le_mul_right k (show t+i+d ≤ t+s by omega)).trans hN
  have hr : (t+i+d)*k = (t+i)*k+k*d := by ring
  have hc := window_card_of_singletons (H:=H) (k:=k) (t:=t+i) (d:=d) (by
    intro j hj
    simpa only [Nat.add_assoc] using hone (i+j) (by omega))
  have hinj := window_mod_injective hk (by omega : 0 < d) (by omega : 1 ≤ (t+i)*k+1)
    (by omega : (t+i)*k+1+k*d ≤ N+1) (fun z hz he => hit z d hz (by omega) he) hc
  have mem (j : ℕ) (hj : j < d) :
      y (i+j) ∈ H ∩ Finset.Ico ((t+i)*k+1) ((t+i)*k+1+k*d) := by
    obtain ⟨hm,hw⟩ := Finset.mem_inter.mp (hy (i+j) (by omega))
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hw
    have hll := Nat.mul_le_mul_right k (show t+i ≤ t+(i+j) by omega)
    have huu := Nat.mul_le_mul_right k (show t+(i+j)+1 ≤ t+i+d by omega)
    exact Finset.mem_inter.mpr ⟨hm,Finset.mem_Ico.mpr (by omega)⟩
  intro he
  have eqy : y (i+a) = y (i+b) := hinj (mem a (by omega)) (mem b hbd) he
  have ha := (Finset.mem_inter.mp (hy (i+a) (by omega))).2
  have hb := (Finset.mem_inter.mp (hy (i+b) (by omega))).2
  rw [eqy] at ha
  have := E142Uniform.different_blocks ha hb
  omega

theorem seed_deficit_residue {k t s N : ℕ} {H : Finset ℕ} {y : ℕ → ℕ}
    (hk : 0 < k) (ho : k%2=1) (hs : 3 ≤ s) (hN : (t+s)*k ≤ N) (hit : Hits k N H)
    (hone : ∀ j < s, (H ∩ block k (t+j)).card=1) (hy : ∀ j < s, y j ∈ H ∩ block k (t+j)) :
    ∃ r : ℕ, (r=0 ∨ r=2 ∨ r=4) ∧ ∀ i, i+1 < s → (k-(y (i+1)-y i))%6 = r := by
  let D := fun i => k-(y (i+1)-y i)
  have hgap (i : ℕ) (hi : i+1 < s) : y i < y (i+1) ∧ y (i+1)-y i ≤ k :=
    singleton_run_gap_bounds (n:=s-1) hk (by simpa only [show t+(s-1)+1=t+s by omega] using hN)
      hit (fun j hj => hone j (by omega)) (fun j hj => hy j (by omega)) (by omega)
  have parity (i : ℕ) (hi : i+1 < s) : D i%2=0 := by
    have he := window_distinct (i:=i) (a:=0) (b:=1) (d:=2) hk hN hit hone hy (by omega) (by omega) (by omega)
    simp only [Nat.add_zero] at he
    obtain ⟨_,_⟩ := hgap i hi
    dsimp [D]
    omega
  have mod3 (i : ℕ) (hi : i+2 < s) : D (i+1)%3=D i%3 := by
    have h01 := window_distinct (i:=i) (a:=0) (b:=1) (d:=3) hk hN hit hone hy (by omega) (by omega) (by omega)
    have h02 := window_distinct (i:=i) (a:=0) (b:=2) (d:=3) hk hN hit hone hy (by omega) (by omega) (by omega)
    have h12 := window_distinct (i:=i) (a:=1) (b:=2) (d:=3) hk hN hit hone hy (by omega) (by omega) (by omega)
    simp only [Nat.add_zero] at h01 h02
    rw [show i+2=i+1+1 by omega] at h02 h12
    obtain ⟨h1,h2⟩ := hgap i (by omega)
    obtain ⟨h3,h4⟩ := hgap (i+1) (by omega)
    have hm := (three_residues h01 h02 h12).symm.add_left k
    apply Nat.ModEq.add_left_cancel' (y (i+1)+y (i+1+1))
    have e₁ : y (i+1)+y (i+1+1)+D (i+1) = k+(y (i+1)+y (i+1)) := by dsimp [D]; omega
    have e₂ : y (i+1)+y (i+1+1)+D i = k+(y i+y (i+1+1)) := by dsimp [D]; omega
    rw [e₁,e₂]
    exact hm
  refine ⟨D 0%6, ?_, ?_⟩
  · have := parity 0 (by omega)
    omega
  · intro i hi
    change D i%6=D 0%6
    induction i with
    | zero => rfl
    | succ i ih =>
      have he := ih (by omega)
      have hm := mod3 i (by omega)
      have h₁ := parity i (by omega)
      have h₂ := parity (i+1) hi
      exact ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp
        ⟨h₂.trans h₁.symm, hm⟩).trans he

end E142MRST41

/- Three disjoint groups of rows in the singleton-seed argument of team note #185028, @hrishikeshio. -/

namespace E142MRST41

open E142Sublinear

private theorem good_group {s L : ℕ} (hfit : 3*s ≤ L) (E : Finset ℕ) (hE : E.card ≤ 2) :
    ∃ t, t+s ≤ L ∧ ∀ i<s, t+i ∉ E := by
  by_contra! hnone
  obtain ⟨a,ha,haE⟩ := hnone 0 (by omega)
  obtain ⟨b,hb,hbE⟩ := hnone s (by omega)
  obtain ⟨c,hc,hcE⟩ := hnone (2*s) (by omega)
  simp only [Nat.zero_add] at haE
  let T : Finset ℕ := {a,s+b,2*s+c}
  have hsub : T ⊆ E := by
    intro v hv
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have heq : T.card=3 := by
    simp [T,show a ≠ s+b by omega,show a ≠ 2*s+c by omega,show s+b ≠ 2*s+c by omega]
  have := Finset.card_le_card hsub
  omega

theorem seed_full_rows {p : ℕ} (hp : p.Prime) (h53 : 53 ≤ p) (H : Finset ℕ)
    (hc : H.card=p+1) (hit : Hits (p+2) (p*(p+1)+3) H) :
    ∃ t, t+p/3 ≤ p-1 ∧ ∀ i<p/3, (H ∩ block (p+2) (t+i)).card=1 := by
  let k := p+2
  let N := p*(p+1)+3
  have hfull : (k-3)*k ≤ N := by
    dsimp [k,N]
    have h1 : p+2-3+1=p := by omega
    have h := congrArg (fun j : ℕ => j*(p+2)) h1
    nlinarith
  have hnon (t : ℕ) (ht : t < k-3) : (H ∩ block k t).Nonempty := by
    have hend := (Nat.mul_le_mul_right k (show t+1≤k-3 by omega)).trans hfull
    rw [Nat.succ_mul] at hend
    obtain ⟨j,hj,hjH⟩ := hit (t*k+1) 1 (by omega) (by omega) (by dsimp [k,N] at *; omega)
    exact ⟨_,Finset.mem_inter.mpr ⟨hjH,Finset.mem_Ico.mpr (by rw [Nat.succ_mul]; dsimp [k] at *; omega)⟩⟩
  let E := (Finset.range (k-3)).filter fun t => 1 < (H ∩ block k t).card
  have hE : E.card ≤ 2 := heavy_block_count (by dsimp [k]; omega) H (by dsimp [k]; omega) hnon
  have h3 : p%3 ≠ 0 := by
    intro he
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  obtain ⟨t,ht,htE⟩ := good_group (s:=p/3) (L:=k-3) (by dsimp [k]; omega) E hE
  refine ⟨t,by dsimp [k] at *; omega,?_⟩
  intro i hi
  have hinside : t+i < k-3 := by omega
  have hn := Finset.card_pos.mpr (hnon (t+i) hinside)
  have hbad := htE i hi
  simp only [E,Finset.mem_filter,Finset.mem_range,hinside,true_and,not_lt] at hbad
  change (H ∩ block k (t+i)).card=1
  omega

end E142MRST41

/-
# A long singleton seed with spacing `p`

This formalizes the first part of @hrishikeshio's proof in Left to Solve team note
#185028. Sliding complete residue windows give the offset congruences as in
Korsky's Lemma 2.1. Two and three consecutive rows determine the common
deficit modulo six. Rigidity then determines its exact value.
-/

namespace E142MRST41

open E142Sublinear E142RunRigidity

/-- A budget of p+1 marked positions forces exactly one mark in each of a run of
`⌊p/3⌋` rows, with their marked positions forming a progression of difference p. -/
theorem long_singleton_seed_rows {p : ℕ} (hp : p.Prime) (h53 : 53 ≤ p) (hnp : ¬(p+2).Prime)
    (H : Finset ℕ) (hc : H.card=p+1) (hit : Hits (p+2) (p*(p+1)+3) H) :
    ∃ t a, t+p/3 ≤ p-1 ∧ ∀ i < p/3,
      H ∩ block (p+2) (t+i) = {a+i*p} := by
  obtain ⟨t,ht,hone⟩ := seed_full_rows hp h53 H hc hit
  let y (i : ℕ) := if hi : i < p/3 then Classical.choose (Finset.card_eq_one.mp (hone i hi)) else 0
  have hyrow (i : ℕ) (hi : i < p/3) : H ∩ block (p+2) (t+i) = {y i} := by
    simpa only [y,dif_pos hi] using Classical.choose_spec (Finset.card_eq_one.mp (hone i hi))
  have hy (i : ℕ) (hi : i < p/3) : y i ∈ H ∩ block (p+2) (t+i) := by simp [hyrow i hi]
  have hN : (t+p/3)*(p+2) ≤ p*(p+1)+3 := by
    have h1 : p-1+1=p := by omega
    have hm := Nat.mul_le_mul_right (p+2) ht
    have he := congrArg (fun j : ℕ => j*(p+2)) h1
    nlinarith
  have hodd : (p+2)%2=1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have hgap := spacing_of_residues (by omega : 17 ≤ p/3) (by omega : p+2 ≤ 3*(p/3)+4)
    (by omega) hnp (Nat.minFac_prime (by omega)).two_le hN hit hone hy
    (seed_deficit_residue (by omega) hodd (by omega) hN hit hone hy)
  refine ⟨t,y 0,ht,?_⟩
  intro i hi
  rw [hyrow i hi, hgap i hi, Nat.add_sub_cancel]

theorem long_singleton_seed {p : ℕ} (hp : p.Prime) (h53 : 53 ≤ p) (hnp : ¬(p+2).Prime)
    (H : Finset ℕ) (hc : H.card=p+1) (hit : Hits (p+2) (p*(p+1)+3) H) :
    ∃ a, ∀ i < p/3, a+i*p ∈ H := by
  obtain ⟨t,a,_,h⟩ := long_singleton_seed_rows hp h53 hnp H hc hit
  refine ⟨a,?_⟩
  intro i hi
  have hm : a+i*p ∈ H ∩ block (p+2) (t+i) := by rw [h i hi]; simp
  exact (Finset.mem_inter.mp hm).1

end E142MRST41

/- Row coordinates for the Maran–Reddy–Sharma–Tripathi board. -/

namespace E142MRST

def row (k x : ℕ) : ℕ := (x-1)/k

end E142MRST

/- Full rows met by a ray toward the far endpoint of a run. -/

namespace E142MRST

theorem row_mono {k a b : ℕ} (hab : a ≤ b) : row k a ≤ row k b :=
  Nat.div_le_div_right (by omega)

theorem row_bounds {k z : ℕ} (hk : 0 < k) (hz : 0 < z) :
    row k z*k < z ∧ z ≤ (row k z+1)*k := by
  unfold row
  have h₁ := Nat.mul_div_le (z-1) k
  have h₂ := Nat.mod_add_div (z-1) k
  have h₃ := Nat.mod_lt (z-1) hk
  rw [Nat.mul_comm k] at h₁ h₂
  rw [Nat.add_one_mul]
  omega

private theorem complete_residue {p b : ℕ} (hp : 0 < p) (c : ℕ) :
    ∃ w, b ≤ w ∧ w < b+p ∧ w%p=c%p := by
  let v := p*(b/p)+c%p
  have h₁ := Nat.mod_add_div b p
  have h₂ := Nat.mod_lt b hp
  have h₃ := Nat.mod_lt c hp
  have hv : v%p=c%p := by simp [v, Nat.add_mod]
  by_cases h : b ≤ v
  · exact ⟨v,h,by dsimp [v]; omega,hv⟩
  · exact ⟨v+p,by dsimp [v] at *; omega,by omega,by simp [hv]⟩

private theorem row_witness {p k : ℕ} (hp : 0 < p) (hpk : p ≤ k) (t c : ℕ) :
    ∃ w, row k w=t ∧ t*k<w ∧ w≤(t+1)*k ∧ w%p=c%p := by
  obtain ⟨w,hlo,hhi,hw⟩ := complete_residue (b:=t*k+1) hp c
  rw [Nat.add_one_mul]
  exact ⟨w, Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_one_mul]; omega), by omega, by omega, hw⟩

theorem middle_row_right {p k x y z : ℕ} (hp : 0 < p) (hpk : p ≤ k)
    (hx : 0 < x) (hxz : x < z) (hzy : z ≤ y) (hrow : row k x < row k z)
    (hxy : y%p=x%p) : ∃ w, x<w ∧ w≤y ∧ row k w=row k z ∧ w%p=x%p := by
  have hm := row_mono (k:=k) hzy
  rcases hm.eq_or_lt with he | hr
  · exact ⟨y,by omega,le_rfl,he.symm,hxy⟩
  obtain ⟨w,hrw,hl,hu,hw⟩ := row_witness hp hpk (row k z) x
  have hb₁ := (row_bounds (show 0<k by omega) hx).2
  have hb₂ := (row_bounds (show 0<k by omega) (show 0<y by omega)).1
  have ha := Nat.mul_le_mul_right k (show row k x+1≤row k z by omega)
  have hb := Nat.mul_le_mul_right k (show row k z+1≤row k y by omega)
  exact ⟨w,by omega,by omega,hrw,hw⟩

theorem middle_row_left {p k x y z : ℕ} (hp : 0 < p) (hpk : p ≤ k)
    (hy : 0 < y) (hyz : y ≤ z) (hzx : z < x) (hrow : row k z < row k x)
    (hxy : y%p=x%p) : ∃ w, y≤w ∧ w<x ∧ row k w=row k z ∧ w%p=x%p := by
  have hm := row_mono (k:=k) hyz
  rcases hm.eq_or_lt with he | hr
  · exact ⟨y,le_rfl,by omega,he,hxy⟩
  obtain ⟨w,hrw,hl,hu,hw⟩ := row_witness hp hpk (row k z) x
  have hb₁ := (row_bounds (show 0<k by omega) hy).2
  have hb₂ := (row_bounds (show 0<k by omega) (show 0<x by omega)).1
  have ha := Nat.mul_le_mul_right k (show row k y+1≤row k z by omega)
  have hb := Nat.mul_le_mul_right k (show row k z+1≤row k x by omega)
  exact ⟨w,by omega,by omega,hrw,hw⟩

theorem row_dist_le {k x z : ℕ} (hk : 0<k) (hx : 0<x) (hz : 0<z)
    (hr : row k x=row k z) : Nat.dist z x ≤ k-1 := by
  have h₁ := row_bounds hk hx
  have h₂ := row_bounds hk hz
  rw [← hr, Nat.add_one_mul] at h₂
  rw [Nat.add_one_mul] at h₁
  unfold Nat.dist
  omega

theorem row_distance_one {k x z : ℕ} (hk : 0<k) (hx : 0<x) (hz : 0<z)
    (hl : z ≤ x+k) : row k z ≤ row k x+1 := by
  by_contra! hb
  have hm := Nat.mul_le_mul_right k (show row k x+1+1≤row k z by omega)
  have h₁ := (row_bounds hk hx).2
  have h₂ := (row_bounds hk hz).1
  rw [Nat.add_one_mul (row k x+1)] at hm
  omega

end E142MRST

/- Select one marked point from each occupied row, preferring a prescribed residue class. -/

namespace E142MRST

theorem reserve_rows {H : Finset ℕ} {k p c : ℕ}
    (occupied : ∀ t < p-1, ∃ x ∈ H, row k x = t) (hcard : H.card ≤ p+1) :
    ∃ rep : ℕ → ℕ, (∀ t < p-1, rep t ∈ H ∧ row k (rep t) = t ∧
      ((∃ x ∈ H, row k x = t ∧ x%p = c) → rep t % p = c)) ∧
      (H \ (Finset.range (p-1)).image rep).card ≤ 2 := by
  classical
  have pick (t : ℕ) (ht : t < p-1) :
      ∃ r ∈ H, row k r = t ∧ ((∃ x ∈ H, row k x = t ∧ x%p = c) → r%p = c) := by
    by_cases h : ∃ x ∈ H, row k x = t ∧ x%p = c
    · obtain ⟨x, hx, hr, hc⟩ := h
      exact ⟨x, hx, hr, fun _ => hc⟩
    · obtain ⟨x, hx, hr⟩ := occupied t ht
      exact ⟨x, hx, hr, fun he => (h he).elim⟩
  let rep (t : ℕ) := if ht : t < p-1 then (pick t ht).choose else 0
  have spec (t : ℕ) (ht : t < p-1) : rep t ∈ H ∧ row k (rep t) = t ∧
      ((∃ x ∈ H, row k x = t ∧ x%p = c) → rep t % p = c) := by
    simpa only [rep, dif_pos ht] using (pick t ht).choose_spec
  refine ⟨rep, spec, ?_⟩
  have sub : (Finset.range (p-1)).image rep ⊆ H := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact (spec t (Finset.mem_range.mp ht)).1
  have inj : Set.InjOn rep (↑(Finset.range (p-1)) : Set ℕ) := by
    intro t ht u hu he
    exact (spec t (Finset.mem_range.mp ht)).2.1.symm.trans
      ((congrArg (row k) he).trans (spec u (Finset.mem_range.mp hu)).2.1)
  rw [Finset.card_sdiff_of_subset sub, Finset.card_image_of_injOn inj, Finset.card_range]
  omega

theorem occupied_of_hits {H : Finset ℕ} {k p N : ℕ}
    (hk : 0 < k) (hlen : (p-1)*k ≤ N) (hits : E142Sublinear.Hits k N H) :
    ∀ t < p-1, ∃ x ∈ H, row k x = t := by
  intro t ht
  have hbound := (Nat.mul_le_mul_right k (show t+1 ≤ p-1 by omega)).trans hlen
  rw [Nat.succ_mul] at hbound
  obtain ⟨j, hj, hm⟩ := hits (t*k+1) 1 (by omega) (by omega) (by omega)
  refine ⟨t*k+1+j*1, hm, ?_⟩
  change (t*k+1+j*1-1)/k = t
  rw [show t*k+1+j*1-1 = j+t*k by omega, Nat.add_mul_div_right _ _ hk,
    Nat.div_eq_of_lt hj, Nat.zero_add]

end E142MRST

/- A ray can hit only an excess mark, its own row representative, or the one backward neighbor. -/

namespace E142MRST

def Preferred (H : Finset ℕ) (L k p x : ℕ) (rep : ℕ → ℕ) : Prop :=
  ∀ t < L, rep t ∈ H ∧ row k (rep t) = t ∧
    ((∃ w∈H, row k w=t ∧ w%p=x%p) → rep t%p=x%p)

theorem route_right {H : Finset ℕ} {L k p x y z : ℕ} {rep : ℕ → ℕ}
    (hp : 0<p) (hpk : p≤k) (hx : 0<x) (hz : 0<z) (hzH : z∈H)
    (hr : Preferred H L k p x rep) (hoff : z%p≠x%p)
    (hback : x≤z+k) (hfwd : z≤y) (hres : y%p=x%p)
    (hc : ∀ w, x<w → w≤y → w%p=x%p → w∈H) :
    z ∈ H \ (Finset.range L).image rep ∨
    (z=rep (row k x) ∧ Nat.dist z x ≤ k-1) ∨
    (z=rep (row k x-1) ∧ z<x) := by
  classical
  by_cases he : z ∈ (Finset.range L).image rep
  · obtain ⟨i,hi,hir⟩ := Finset.mem_image.mp he
    obtain ⟨_,hti,hprefer⟩ := hr i (Finset.mem_range.mp hi)
    rw [hir] at hti hprefer
    rcases lt_trichotomy (row k z) (row k x) with hl | heq | hg
    · have hm := row_distance_one (show 0<k by omega) hz hx hback
      have hzx : z<x := by
        by_contra! h
        exact (not_le_of_gt hl) (row_mono h)
      have hi' : row k x-1=i := by omega
      exact Or.inr (Or.inr ⟨by simpa only [hi'] using hir.symm,hzx⟩)
    · exact Or.inr (Or.inl ⟨by simpa only [← heq,hti] using hir.symm, row_dist_le (by omega) hx hz heq.symm⟩)
    · have hxz : x<z := by
        by_contra! h
        exact (not_le_of_gt hg) (row_mono h)
      obtain ⟨w,hw₁,hw₂,hwr,hw⟩ := middle_row_right hp hpk hx hxz hfwd hg hres
      exact (hoff (hprefer ⟨w,hc w hw₁ hw₂ hw,hwr.trans hti,hw⟩)).elim
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨hzH,he⟩)

theorem route_left {H : Finset ℕ} {L k p x y z : ℕ} {rep : ℕ → ℕ}
    (hp : 0<p) (hpk : p≤k) (hx : 0<x) (hy : 0<y) (hz : 0<z) (hzH : z∈H)
    (hr : Preferred H L k p x rep) (hoff : z%p≠x%p)
    (hback : z≤x+k) (hfwd : y≤z) (hres : y%p=x%p)
    (hc : ∀ w, y≤w → w<x → w%p=x%p → w∈H) :
    z ∈ H \ (Finset.range L).image rep ∨
    (z=rep (row k x) ∧ Nat.dist z x ≤ k-1) ∨
    (z=rep (row k x+1) ∧ x<z) := by
  classical
  by_cases he : z ∈ (Finset.range L).image rep
  · obtain ⟨i,hi,hir⟩ := Finset.mem_image.mp he
    obtain ⟨_,hti,hprefer⟩ := hr i (Finset.mem_range.mp hi)
    rw [hir] at hti hprefer
    rcases lt_trichotomy (row k z) (row k x) with hl | heq | hg
    · have hzx : z<x := by
        by_contra! h
        exact (not_le_of_gt hl) (row_mono h)
      obtain ⟨w,hw₁,hw₂,hwr,hw⟩ := middle_row_left hp hpk hy hfwd hzx hl hres
      exact (hoff (hprefer ⟨w,hc w hw₁ hw₂ hw,hwr.trans hti,hw⟩)).elim
    · exact Or.inr (Or.inl ⟨by simpa only [← heq,hti] using hir.symm, row_dist_le (by omega) hx hz heq.symm⟩)
    · have hm := row_distance_one (show 0<k by omega) hx hz hback
      have hxz : x<z := by
        by_contra! h
        exact (not_le_of_gt hg) (row_mono h)
      have hi' : row k x+1=i := by omega
      exact Or.inr (Or.inr ⟨by simpa only [hi'] using hir.symm,hxz⟩)
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨hzH,he⟩)

end E142MRST

/- # Which distances can meet a test progression through a missing site? -/

namespace E142MRST

def GeneralHit (p d z : ℕ) : Prop := d ∣ z ∧ z / d ≤ p - 1

def RayCover (p s u v w t : ℕ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ s →
    GeneralHit p d u ∨ GeneralHit p d v ∨ GeneralHit p d w ∨ t = d ∨ t = 2*d

end E142MRST

/- Turn the two excess marks and the two eligible row representatives into fixed distances. -/

namespace E142MRST

def RayCertificate (p s : ℕ) : Prop :=
  ∃ u v w t : ℕ, (1 ≤ u ∧ u ≤ p+1) ∧
    (1 ≤ v ∧ v ≤ (p-1)*s) ∧ (1 ≤ w ∧ w ≤ (p-1)*s) ∧
    (1 ≤ t ∧ t ≤ 2*s) ∧ RayCover p s u v w t

private def clipped (m r : ℕ) : ℕ := if 1 ≤ r ∧ r ≤ m then r else 1

private theorem clipped_bounds {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    1 ≤ clipped m r ∧ clipped m r ≤ m := by
  unfold clipped
  split <;> omega

private theorem clipped_eq {m r : ℕ} (hr : 1 ≤ r) (hm : r ≤ m) : clipped m r = r :=
  if_pos ⟨hr,hm⟩

theorem distance_certificate {p s x own neighbor : ℕ} {E : Finset ℕ}
    (hp : 2 ≤ p) (hs : 1 ≤ s) (he : E.card ≤ 2)
    (H : ∀ d, 1 ≤ d → d ≤ s → ∃ z : ℕ, 0 < Nat.dist z x ∧
      d ∣ Nat.dist z x ∧ Nat.dist z x ≤ (p-1)*d ∧
      (z ∈ E ∨ (z=own ∧ Nat.dist z x ≤ p+1) ∨
        (z=neighbor ∧ (Nat.dist z x=d ∨ Nat.dist z x=2*d)))) : RayCertificate p s := by
  let e₁ := E142Sublinear.point E 0
  let e₂ := E142Sublinear.point E 1
  let M := (p-1)*s
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨clipped (p+1) (Nat.dist own x),clipped M (Nat.dist e₁ x),clipped M (Nat.dist e₂ x),
    clipped (2*s) (Nat.dist neighbor x),clipped_bounds (by omega) _,
    clipped_bounds hM _,clipped_bounds hM _,clipped_bounds (by omega) _,?_⟩
  intro d hd hds
  obtain ⟨z,hpos,hdiv,hsize,hcase⟩ := H d hd hds
  have hh : GeneralHit p d (Nat.dist z x) :=
    ⟨hdiv,Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])⟩
  have hzM := hsize.trans (Nat.mul_le_mul_left (p-1) hds)
  rcases hcase with hex | ⟨rfl,ho⟩ | ⟨rfl,hn⟩
  · obtain ⟨i,hi,hz⟩ := E142Sublinear.exists_index hex
    have hc : i=0 ∨ i=1 := by omega
    rcases hc with rfl | rfl
    · right; left
      change GeneralHit p d (clipped M (Nat.dist (E142Sublinear.point E 0) x))
      rwa [hz,clipped_eq hpos hzM]
    · right; right; left
      change GeneralHit p d (clipped M (Nat.dist (E142Sublinear.point E 1) x))
      rwa [hz,clipped_eq hpos hzM]
  · left
    rwa [clipped_eq hpos ho]
  · right; right; right
    rwa [clipped_eq hpos (by omega)]

end E142MRST

/- # Two short-sided rays through a hole-free point

In a progression with p+2 terms, a center of index 2 or p−1 has all
nonzero index displacements strictly smaller than p. For a prime p and
positive step d<p, a hit away from the center changes the residue modulo p.
-/
namespace E142MRST
open E142Sublinear

private lemma ray_index {p N x d a c : ℕ} {H : Finset ℕ} (hp : p.Prime)
    (hits : Hits (p+2) N H) (miss : x ∉ H) (ha : 1 ≤ a) (hd : 0 < d) (hdp : d < p)
    (hc : 2 ≤ c) (hcp : c ≤ p-1) (e : x = a+c*d) (hend : a+(p+1)*d ≤ N) :
    ∃ i < p+2, a+i*d ∈ H ∧ (a+i*d)%p ≠ x%p ∧
      0 < Nat.dist (a+i*d) x ∧ d ∣ Nat.dist (a+i*d) x ∧
      Nat.dist (a+i*d) x ≤ (p-1)*d ∧ Nat.dist (a+i*d) x = Nat.dist i c * d := by
  obtain ⟨i, hi, hz⟩ := hits a d ha hd (by simpa using hend)
  have hdis : Nat.dist (a+i*d) x = Nat.dist i c*d := by
    rw [e, Nat.dist_add_add_left, Nat.dist_mul_right]
  have hpos := Nat.dist_pos_of_ne (show a+i*d ≠ x from fun h => miss (h ▸ hz))
  have ht0 : 0 < Nat.dist i c := by
    by_contra! h
    rw [show Nat.dist i c = 0 by omega, Nat.zero_mul] at hdis
    omega
  have htp : Nat.dist i c < p := by unfold Nat.dist; omega
  refine ⟨i, hi, hz, ?_, hpos, ?_, ?_, hdis⟩
  · intro eq
    have heq : a+i*d ≡ x [MOD p] := eq
    have div : p ∣ Nat.dist (a+i*d) x := by
      rcases le_total (a+i*d) x with h | h
      · rwa [Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h]
      · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h]
        exact heq.symm
    rw [hdis] at div
    rcases hp.dvd_mul.mp div with ht | hd'
    · exact htp.not_ge (Nat.le_of_dvd ht0 ht)
    · exact hdp.not_ge (Nat.le_of_dvd hd hd')
  · rw [hdis]
    exact dvd_mul_left _ _
  · rw [hdis]
    exact Nat.mul_le_mul_right d (by omega)

theorem ray_hit_right {p N x d : ℕ} {H : Finset ℕ} (hp : p.Prime)
    (hits : Hits (p+2) N H) (miss : x ∉ H) (hx : p+1 ≤ x)
    (hspace : x+(p/3)*p ≤ N) (hd : 0 < d) (hds : d ≤ p/3) :
    ∃ z ∈ H, x-2*d ≤ z ∧ z ≤ x+(p-1)*d ∧ z%p ≠ x%p ∧
      0 < Nat.dist z x ∧ d ∣ Nat.dist z x ∧ Nat.dist z x ≤ (p-1)*d ∧
      (z < x → Nat.dist z x = d ∨ Nat.dist z x = 2*d) := by
  have hsum : (p+1)*d = 2*d+(p-1)*d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hlen : (p-1)*d ≤ (p/3)*p := by
    rw [Nat.mul_comm (p/3) p]
    exact Nat.mul_le_mul (by omega) hds
  obtain ⟨i,hi,hz,hr,hpos,hdiv,hmax,ed⟩ :=
    ray_index (x:=x) (a:=x-2*d) (c:=2) hp hits miss (by omega) hd (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have him := Nat.mul_le_mul_right d (show i ≤ p+1 by omega)
  refine ⟨_, hz, by omega, by omega, hr, hpos, hdiv, hmax, ?_⟩
  intro behind
  have hi2 : i < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have hor : Nat.dist i 2 = 1 ∨ Nat.dist i 2 = 2 := by
    unfold Nat.dist
    omega
  rcases hor with e | e
  · left
    rwa [e, one_mul] at ed
  · right
    rwa [e] at ed

theorem ray_hit_left {p N x d : ℕ} {H : Finset ℕ} (hp : p.Prime)
    (hits : Hits (p+2) N H) (miss : x ∉ H) (hx : (p/3)*p < x)
    (hspace : x+2*(p/3) ≤ N) (hd : 0 < d) (hds : d ≤ p/3) :
    ∃ z ∈ H, x-(p-1)*d ≤ z ∧ z ≤ x+2*d ∧ z%p ≠ x%p ∧
      0 < Nat.dist z x ∧ d ∣ Nat.dist z x ∧ Nat.dist z x ≤ (p-1)*d ∧
      (x < z → Nat.dist z x = d ∨ Nat.dist z x = 2*d) := by
  have hsum : (p+1)*d = 2*d+(p-1)*d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hlen : (p-1)*d ≤ (p/3)*p := by
    rw [Nat.mul_comm (p/3) p]
    exact Nat.mul_le_mul (by omega) hds
  obtain ⟨i,hi,hz,hr,hpos,hdiv,hmax,ed⟩ :=
    ray_index (x:=x) (a:=x-(p-1)*d) (c:=p-1) hp hits miss (by omega) hd (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have him := Nat.mul_le_mul_right d (show i ≤ p+1 by omega)
  refine ⟨_, hz, by omega, by omega, hr, hpos, hdiv, hmax, ?_⟩
  intro behind
  have hlt : p-1 < i := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have hor : Nat.dist i (p-1) = 1 ∨ Nat.dist i (p-1) = 2 := by
    unfold Nat.dist
    omega
  rcases hor with e | e
  · left
    rwa [e, one_mul] at ed
  · right
    rwa [e] at ed

end E142MRST

/- # An interior missing site with a marked ray to the far seed endpoint -/

namespace E142MRST

private lemma residue_offset {p a w : ℕ} (haw : a ≤ w) (hr : w%p = a%p) :
    ∃ j : ℕ, w = a+j*p := by
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' haw).mp hr.symm
  exact ⟨j, by rw [Nat.mul_comm j p]; omega⟩

/-- The missing point can be chosen on the same side as the witness z, so that
all sites of its residue towards the opposite seed endpoint are marked. -/
theorem pick_missing {p N a s z : ℕ} (B : Finset ℕ)
    (hp : 0 < p) (hs : 0 < s) (ha : 1 ≤ a) (hl : a+(s-1)*p ≤ N)
    (seed : ∀ i < s, a+i*p ∈ B)
    (rz : z%p = a%p) (hlo : p+1 ≤ z) (hhi : z+p ≤ N) (hz : z ∉ B) :
    ∃ x y : ℕ, x%p = a%p ∧ y%p = a%p ∧ x ∉ B ∧ y ∈ B ∧
      p+1 ≤ x ∧ x+p ≤ N ∧
      ((y = a+(s-1)*p ∧ x+s*p ≤ y ∧ ∀ w, x<w → w≤y → w%p = a%p → w∈B) ∨
       (y = a ∧ y+s*p ≤ x ∧ ∀ w, y≤w → w<x → w%p = a%p → w∈B)) := by
  have step : (s-1)*p+p = s*p := by
    rw [← Nat.succ_mul, show (s-1).succ = s by omega]
  have beyond (w : ℕ) (haw : a≤w) (hr : w%p=a%p) (hw : w ∉ B) : a+s*p ≤ w := by
    obtain ⟨j, hj⟩ := residue_offset haw hr
    have hsj : s≤j := by
      by_contra! h
      exact hw (hj ▸ seed j h)
    have := Nat.mul_le_mul_right p hsj
    omega
  by_cases hza : z < a
  · let y := a+(s-1)*p
    let F := (Finset.Icc z y).filter fun w => w%p=a%p ∧ w ∉ B
    have hzF : z∈F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [y]; omega⟩, rz, hz⟩
    let x := F.max' ⟨z,hzF⟩
    obtain ⟨hxI,rx,hx⟩ := Finset.mem_filter.mp (F.max'_mem ⟨z,hzF⟩)
    have hxy : x≤y := (Finset.mem_Icc.mp hxI).2
    have hzx : z≤x := (Finset.mem_Icc.mp hxI).1
    have hxa : x<a := by
      by_contra! h
      have := beyond x h rx hx
      dsimp [y] at hxy
      omega
    have hd := Nat.le_of_dvd (by omega : 0<a-x) ((Nat.modEq_iff_dvd' hxa.le).mp rx)
    refine ⟨x,y,rx,by simp [y],hx,seed _ (by omega),by omega,by omega,Or.inl ⟨rfl,?_,?_⟩⟩
    · dsimp [y]
      omega
    · intro w hxw hwy hres
      by_contra hw
      have hwF : w∈F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hwy⟩,hres,hw⟩
      exact (Nat.not_le_of_lt hxw) (F.le_max' w hwF)
  · let F := (Finset.Icc a z).filter fun w => w%p=a%p ∧ w ∉ B
    have hzF : z∈F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,rz,hz⟩
    let x := F.min' ⟨z,hzF⟩
    obtain ⟨hxI,rx,hx⟩ := Finset.mem_filter.mp (F.min'_mem ⟨z,hzF⟩)
    obtain ⟨hax,hxz⟩ := Finset.mem_Icc.mp hxI
    have hfar := beyond x hax rx hx
    have hp' := Nat.mul_le_mul_right p (show 1 ≤ s by omega)
    rw [Nat.one_mul] at hp'
    refine ⟨x,a,rx,rfl,hx,by simpa using seed 0 hs,by omega,by omega,Or.inr ⟨rfl,hfar,?_⟩⟩
    intro w haw hwx hres
    by_contra hw
    have hwF : w∈F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨haw,by omega⟩,hres,hw⟩
    exact (Nat.not_le_of_lt hwx) (F.min'_le w hwF)

end E142MRST

/- # Finite arithmetic obstructions for the four eligible primes below 75

If several ray lengths are assigned to one mark, their least common multiple
divides the distance of that mark. Each assignment also gives an upper bound on
the distance. The search discards a branch as soon as its least common multiple
exceeds its upper bound.
-/

namespace E142MRST
namespace FiniteRays

private structure Constraints where
  divisor : ℕ
  limit : ℕ

private def Constraints.refine (a : Constraints) (d limit : ℕ) : Constraints :=
  ⟨a.divisor.lcm d, min a.limit limit⟩

private def Constraints.fits (a : Constraints) (z : ℕ) : Prop :=
  a.divisor ∣ z ∧ z ≤ a.limit

private def Constraints.viable (a : Constraints) : Bool := decide (a.divisor ≤ a.limit)

private theorem viable_of_fits {a : Constraints} {z : ℕ} (hz : 0 < z) (h : a.fits z) :
    a.viable = true := decide_eq_true ((Nat.le_of_dvd hz h.1).trans h.2)

private theorem fits_refine {a : Constraints} {z d limit : ℕ} (ha : a.fits z)
    (hd : d ∣ z) (hl : z ≤ limit) : (a.refine d limit).fits z :=
  ⟨Nat.lcm_dvd ha.1 hd, le_min ha.2 hl⟩

private theorem fits_general {p d z : ℕ} {a : Constraints}
    (ha : a.fits z) (h : GeneralHit p d z) : (a.refine d (d*(p-1))).fits z := by
  apply fits_refine ha h.1
  calc z = d * (z/d) := (Nat.mul_div_cancel' h.1).symm
       _ ≤ d * (p-1) := Nat.mul_le_mul_left _ h.2

private def possible (p : ℕ) : List ℕ → Constraints → Constraints → Constraints → Constraints → Bool
  | [], _, _, _, _ => true
  | d :: rest, a, b, c, e =>
    let a' := a.refine d (d*(p-1))
    let b' := b.refine d (d*(p-1))
    let c' := c.refine d (d*(p-1))
    let e' := e.refine d (2*d)
    (a'.viable && possible p rest a' b c e) ||
      ((b'.viable && possible p rest a b' c e) ||
        ((c'.viable && possible p rest a b c' e) ||
          (e'.viable && possible p rest a b c e')))

private theorem possible_of_cover {p s u v w t : ℕ} (H : RayCover p s u v w t)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ht : 0 < t) (ds : List ℕ)
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ s) {a b c e : Constraints}
    (ha : a.fits u) (hb : b.fits v) (hc : c.fits w) (he : e.fits t) :
    possible p ds a b c e = true := by
  induction ds generalizing a b c e with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := hds d (by simp)
    have hrest : ∀ n ∈ ds, 1 ≤ n ∧ n ≤ s := fun n hn => hds n (by simp [hn])
    simp only [possible, Bool.or_eq_true, Bool.and_eq_true]
    rcases H d hd hs with h | h | h | h
    · have hf := fits_general ha h
      exact Or.inl ⟨viable_of_fits hu hf, ih hrest hf hb hc he⟩
    · have hf := fits_general hb h
      exact Or.inr (Or.inl ⟨viable_of_fits hv hf, ih hrest ha hf hc he⟩)
    · have hf := fits_general hc h
      exact Or.inr (Or.inr (Or.inl ⟨viable_of_fits hw hf, ih hrest ha hb hf he⟩))
    · have hf : (e.refine d (2*d)).fits t := by
        apply fits_refine he
        · rcases h with h | h <;> simp [h]
        · omega
      exact Or.inr (Or.inr (Or.inr ⟨viable_of_fits ht hf, ih hrest ha hb hc hf⟩))

private def start (p s : ℕ) (ds : List ℕ) :=
  possible p ds ⟨1, p+1⟩ ⟨1, (p-1)*s⟩ ⟨1, (p-1)*s⟩ ⟨1, 2*s⟩

private theorem obstruction {p s u v w t : ℕ} (ds : List ℕ)
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ s) (hcalc : start p s ds = false)
    (hu : 1 ≤ u ∧ u ≤ p+1) (hv : 1 ≤ v ∧ v ≤ (p-1)*s)
    (hw : 1 ≤ w ∧ w ≤ (p-1)*s) (ht : 1 ≤ t ∧ t ≤ 2*s) :
    ¬RayCover p s u v w t := by
  intro H
  have hcover : start p s ds = true :=
    possible_of_cover H hu.1 hv.1 hw.1 ht.1 ds hds
      ⟨one_dvd _, hu.2⟩ ⟨one_dvd _, hv.2⟩ ⟨one_dvd _, hw.2⟩ ⟨one_dvd _, ht.2⟩
  rw [hcalc] at hcover
  contradiction

end FiniteRays

open FiniteRays in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- No two extras, own-row representative, and neighbor representative
cover the test rays at any of the four exceptional lengths. -/
theorem ray_finite {p s u v w t : ℕ} (hp : p=53 ∨ p=61 ∨ p=67 ∨ p=73)
    (hs : s=p/3) (hu : 1≤u ∧ u≤p+1) (hv : 1≤v ∧ v≤(p-1)*s)
    (hw : 1≤w ∧ w≤(p-1)*s) (ht : 1≤t ∧ t≤2*s) : ¬RayCover p s u v w t := by
  subst s
  rcases hp with rfl | rfl | rfl | rfl
  · exact obstruction [17,16,14,13,11,10,9] (by decide) (by decide) hu hv hw ht
  · exact obstruction [20,19,18,17,14,13,11] (by decide) (by decide) hu hv hw ht
  · exact obstruction [22,21,20,19,18,17,13] (by decide) (by decide) hu hv hw ht
  · exact obstruction [24,23,22,21,20,19,18,17] (by decide) (by decide) hu hv hw ht

end E142MRST

/- # The least common multiple bounds the number of covered ray steps -/

namespace E142MRST

/-- Upper bound for the product of the four positive distances. -/
def rayProductBound (s : ℕ) : ℕ := 2*s*(3*s+3)*((3*s+1)*s)^2

private theorem polynomial_step {s : ℕ} (hs : 45 ≤ s) :
    (s+2)*rayProductBound (s+1) ≤ 2*((s+1)*rayProductBound s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  unfold rayProductBound
  ring_nf
  omega

private theorem exponential_dominates {s : ℕ} (hs : 45 ≤ s) :
    (s+1)*rayProductBound s < 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    calc
      _ ≤ 2*((s+1)*rayProductBound s) := polynomial_step hs
      _ < 2*(2^s) := by omega
      _ = _ := by rw [pow_succ, Nat.mul_comm]

theorem rayProductBound_lt_lcm {s : ℕ} (hs : 25 ≤ s) :
    rayProductBound s < Nat.lcmUpto s := by
  by_cases hlarge : 45 ≤ s
  · have hp := exponential_dominates hlarge
    have hl := Chebyshev.two_pow_le_mul_lcmUpto s
    exact Nat.lt_of_mul_lt_mul_left (hp.trans_le hl)
  · interval_cases s <;> decide

theorem rayCover_lcm_dvd {p s u v w t : ℕ} (hc : RayCover p s u v w t) :
    Nat.lcmUpto s ∣ t*u*(v*w) := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hd
  change d ∣ t*u*(v*w)
  rcases hc d h₁ h₂ with hu | hv | hw | ht | ht
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu.1 t) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hv.1 w) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hw.1 v) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (ht ▸ dvd_refl d) u) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (ht ▸ dvd_mul_left d 2) u) _

theorem ray_large {p s u v w t : ℕ} (hs : s=p/3) (hlarge : 25 ≤ s)
    (hu : 1≤u ∧ u≤p+1) (hv : 1≤v ∧ v≤(p-1)*s)
    (hw : 1≤w ∧ w≤(p-1)*s) (ht : 1≤t ∧ t≤2*s) : ¬RayCover p s u v w t := by
  intro hc
  have hp : p-1 ≤ 3*s+1 := by omega
  have hpos : 0 < t*u*(v*w) := by
    obtain ⟨_,_⟩ := hu
    obtain ⟨_,_⟩ := hv
    obtain ⟨_,_⟩ := hw
    obtain ⟨_,_⟩ := ht
    positivity
  have hl := Nat.le_of_dvd hpos (rayCover_lcm_dvd hc)
  have hupper : t*u*(v*w) ≤ rayProductBound s := by
    unfold rayProductBound
    rw [sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul ht.2 (by omega))
      (Nat.mul_le_mul (hv.2.trans (Nat.mul_le_mul_right _ hp))
        (hw.2.trans (Nat.mul_le_mul_right _ hp)))
  exact (rayProductBound_lt_lcm hlarge).not_ge (hl.trans hupper)

end E142MRST

/- # Arithmetic impossibility of covering all the test rays -/

namespace E142MRST

private theorem small_primes {p : ℕ} (hp : 53 ≤ p) (hl : p ≤ 74) (hprime : p.Prime)
    (hcomposite : ¬(p+2).Prime) : p=53 ∨ p=61 ∨ p=67 ∨ p=73 := by
  interval_cases p <;> revert hprime hcomposite <;> decide

/-- A representative in the same row, two extra marks anywhere, and a representative
in the adjacent row leave at least one of the test progressions uncovered. -/
theorem no_rayCover {p s u v w t : ℕ} (hprime : p.Prime) (hcomposite : ¬(p+2).Prime)
    (hp : 53 ≤ p) (hs : s=p/3) (hu : 1≤u ∧ u≤p+1) (hv : 1≤v ∧ v≤(p-1)*s)
    (hw : 1≤w ∧ w≤(p-1)*s) (ht : 1≤t ∧ t≤2*s) : ¬RayCover p s u v w t := by
  by_cases hlarge : 25 ≤ s
  · exact ray_large hs hlarge hu hv hw ht
  · exact ray_finite (small_primes hp (by omega) hprime hcomposite) hs hu hv hw ht

end E142MRST

/- A missing interior residue would provide a four-distance cover of every test step. -/

namespace E142MRST
open E142Sublinear

theorem missing_ray_certificate {p N a z : ℕ} {H : Finset ℕ}
    (hp : p.Prime) (h53 : 53≤p) (hn : N=p*(p+1)+3)
    (hb : H⊆Finset.Icc 1 N) (hh : H.card≤p+1) (hits : Hits (p+2) N H)
    (ha : 1≤a) (hl : a+(p/3-1)*p≤N) (seed : ∀ i<p/3, a+i*p∈H)
    (hzr : z%p=a%p) (hlo : p+1≤z) (hhi : z+p≤N) (hz : z∉H) :
    RayCertificate p (p/3) := by
  obtain ⟨x,y,hxr,hyr,hxm,hyH,hxp,hxN,hor⟩ :=
    pick_missing H hp.pos (by omega) ha hl seed hzr hlo hhi hz
  have hlen : (p-1)*(p+2)≤N := by
    have h : p-1+1=p := by omega
    have he := congrArg (fun b : ℕ => b*(p+2)) h
    simp only [Nat.add_one_mul] at he
    nlinarith
  obtain ⟨rep,hspec,he⟩ := reserve_rows (c:=x%p)
    (occupied_of_hits (by omega : 0<p+2) hlen hits) hh
  have hr : Preferred H (p-1) (p+2) p x rep := hspec
  have hy := Finset.mem_Icc.mp (hb hyH)
  have hres : y%p=x%p := hyr.trans hxr.symm
  have hds (d : ℕ) (hd : d≤p/3) : (p-1)*d ≤ (p/3)*p :=
    (Nat.mul_le_mul (Nat.sub_le p 1) hd).trans_eq (Nat.mul_comm _ _)
  rcases hor with ⟨_,hxy,hstrip⟩ | ⟨_,hyx,hstrip⟩
  · apply distance_certificate (own:=rep (row (p+2) x))
      (neighbor:=rep (row (p+2) x-1)) (x:=x) (by omega) (by omega) he
    intro d hd hstep
    obtain ⟨u,hu,h₁,h₂,hm,hpos,hdiv,hsize,hshort⟩ :=
      ray_hit_right hp hits hxm hxp (by omega) hd hstep
    have hpu := (Finset.mem_Icc.mp (hb hu)).1
    have hd' := hds d hstep
    obtain hc | hc | ⟨heq,hlt⟩ := route_right hp.pos (by omega) (by omega) hpu hu hr hm
      (by omega) (by omega) hres (fun w hw hy' hmod => hstrip w hw hy' (hmod.trans hxr))
    · exact ⟨u,hpos,hdiv,hsize,Or.inl hc⟩
    · exact ⟨u,hpos,hdiv,hsize,Or.inr (Or.inl ⟨hc.1,by omega⟩)⟩
    · exact ⟨u,hpos,hdiv,hsize,Or.inr (Or.inr ⟨heq,hshort hlt⟩)⟩
  · apply distance_certificate (own:=rep (row (p+2) x))
      (neighbor:=rep (row (p+2) x+1)) (x:=x) (by omega) (by omega) he
    intro d hd hstep
    obtain ⟨u,hu,h₁,h₂,hm,hpos,hdiv,hsize,hshort⟩ :=
      ray_hit_left hp hits hxm (by omega) (by omega) hd hstep
    have hpu := (Finset.mem_Icc.mp (hb hu)).1
    have hd' := hds d hstep
    obtain hc | hc | ⟨heq,hlt⟩ := route_left hp.pos (by omega) (by omega) hy.1 hpu hu hr hm
      (by omega) (by omega) hres (fun w hy' hw hmod => hstrip w hy' hw (hmod.trans hxr))
    · exact ⟨u,hpos,hdiv,hsize,Or.inl hc⟩
    · exact ⟨u,hpos,hdiv,hsize,Or.inr (Or.inl ⟨hc.1,by omega⟩)⟩
    · exact ⟨u,hpos,hdiv,hsize,Or.inr (Or.inr ⟨heq,hshort hlt⟩)⟩

theorem interior_seed_marked {p N a z : ℕ} {H : Finset ℕ}
    (hp : p.Prime) (hk : ¬(p+2).Prime) (h53 : 53≤p) (hn : N=p*(p+1)+3)
    (hb : H⊆Finset.Icc 1 N) (hh : H.card≤p+1) (hits : Hits (p+2) N H)
    (ha : 1≤a) (hl : a+(p/3-1)*p≤N) (seed : ∀ i<p/3, a+i*p∈H)
    (hzr : z%p=a%p) (hlo : p+1≤z) (hhi : z+p≤N) : z ∈ H := by
  by_contra hz
  obtain ⟨u,v,w,t,hu,hv,hw,ht,hr⟩ := missing_ray_certificate hp h53 hn hb hh hits
    ha hl seed hzr hlo hhi hz
  exact no_rayCover hp hk h53 rfl hu hv hw ht hr

end E142MRST

/- # Counting the marked interior sites and the three long progressions -/

namespace E142MRST
open E142Sublinear

/-- The interior contains a common block of `p−1` marked sites. Among the
three length-`p+2` progressions starting at 1, 2 and 3, any progression in
that same residue has one more interior site beyond the common block. -/
theorem terminal_count {p N a : ℕ} {H : Finset ℕ} (hp : 4 ≤ p)
    (hn : N=p*(p+1)+3) (hh : H.card ≤ p+1) (hits : Hits (p+2) N H)
    (interior : ∀ z, z%p=a%p → p+1≤z → z+p≤N → z∈H) : False := by
  classical
  have hp0 : 0 < p := by omega
  let r := if a%p=0 then p else a%p
  have hamod := Nat.mod_lt a hp0
  have hr : 1 ≤ r ∧ r ≤ p ∧ r%p=a%p := by
    by_cases h : a%p=0
    · rw [show r=p by simp [r,h]]
      exact ⟨hp0, le_rfl, by simp [h]⟩
    · rw [show r=a%p by simp [r,h]]
      exact ⟨by omega, hamod.le, Nat.mod_eq_of_lt hamod⟩
  let B := (Finset.Icc 1 (p-1)).image (fun i => r+i*p)
  have inj : Function.Injective (fun i => r+i*p) := fun _ _ hij =>
    Nat.mul_right_cancel hp0 (Nat.add_left_cancel hij)
  have hcard : B.card=p-1 := by simp [B, Finset.card_image_of_injective _ inj]
  have hsize : p*(p+1)=p*p+p := by ring
  have hB : B ⊆ H := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    have hlo' : p ≤ i*p := by simpa using Nat.mul_le_mul_right p hlo
    have hhi' : i*p+p ≤ p*p := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right p (show i+1 ≤ p by omega)
    apply interior
    · simpa using hr.2.2
    · omega
    · omega
  have extra (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ 3) :
      ∃ y ∈ H, y%p=b ∧ y∉B := by
    have hbp : b < p := by omega
    by_cases hbr : b=r
    · subst b
      refine ⟨r+p*p, interior _ (by simpa using hr.2.2) ?_ ?_,
        by simp [Nat.mod_eq_of_lt hbp], ?_⟩
      · have hmul : p ≤ p*p := by simpa using Nat.mul_le_mul_right p (show 1≤p by omega)
        omega
      · omega
      · rintro hy
        obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp hy
        have he := inj heq
        have := (Finset.mem_Icc.mp hi).2
        omega
    · have hmod : b ≠ r%p := by
        rcases lt_or_eq_of_le hr.2.1 with hr' | hr'
        · simpa [Nat.mod_eq_of_lt hr'] using hbr
        · simp [hr',show b≠0 by omega]
      have hfit : b+(p+2-1)*p ≤ N := by
        rw [show p+2-1=p+1 by omega, Nat.mul_comm (p+1) p]
        omega
      obtain ⟨j,_,hj⟩ := hits b p hb hp0 hfit
      refine ⟨b+j*p,hj,by simp [Nat.mod_eq_of_lt hbp],?_⟩
      rintro hy
      obtain ⟨i,_,heq⟩ := Finset.mem_image.mp hy
      apply hmod
      simpa [Nat.mod_eq_of_lt hbp] using congrArg (fun x => x%p) heq.symm
  obtain ⟨x,hx,hxmod,hxn⟩ := extra 1 (by decide) (by decide)
  obtain ⟨y,hy,hymod,hyn⟩ := extra 2 (by decide) (by decide)
  obtain ⟨z,hz,hzmod,hzn⟩ := extra 3 (by decide) (by decide)
  have hxy : x ≠ y := by rintro rfl; omega
  have hxz : x ≠ z := by rintro rfl; omega
  have hyz : y ≠ z := by rintro rfl; omega
  have hsub : insert x (insert y (insert z B)) ⊆ H := by
    exact Finset.insert_subset hx (Finset.insert_subset hy (Finset.insert_subset hz hB))
  have hfinal := Finset.card_le_card hsub
  simp [Finset.card_insert_of_notMem,hxy,hxz,hyz,hxn,hyn,hzn,hcard] at hfinal
  omega

end E142MRST

/- # A reflected prime-step construction for mixed van der Waerden numbers

Maran, Reddy, Sharma and Tripathi, *A class of mixed van der Waerden numbers*,
Theorem 2.1, Case I, p. 888 (https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf).
At k = p+2, reflecting their singleton color classes in [1,N] gives the set below.
Their statement specifies composite k and its largest prime at most k. The proof here verifies
this explicit coloring whenever p is prime. Finite examples are recorded in project team note #178752.
-/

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

/- # Relating finite covers to maximum AP-free cardinalities -/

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

/- # Small transversals for arithmetic progressions in an interval -/

namespace E142Sublinear

/-- The interval admits a transversal of size at most `k - 1` for its length-`k` progressions. -/
def SmallCover (k N : ℕ) : Prop :=
  ∃ B ⊆ Finset.Icc 1 N, B.card ≤ k - 1 ∧ Hits k N B

end E142Sublinear

/- # Small covers and the maximum size of a progression-free subset -/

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

/- # The endpoint of the small-cover interval -/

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

/- # The lower endpoint for prime `k − 2`

The reflected construction of Maran, Reddy, Sharma and Tripathi (Theorem 2.1,
Case I) supplies singleton color classes through `p * (p + 1) + 2`.
-/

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

/- # Mixed van der Waerden colorings with one long color

The palette `Option (Fin (k - 1))` has one distinguished color `none`. The
remaining colors each forbid a pair of distinct equally colored integers.
-/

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

/- # The exact diagonal mixed van der Waerden number for large eligible primes

The upper-bound argument follows @hrishikeshio's Left to Solve team note
#185028. The lower bound uses Theorem 2.1 of Maran, Reddy, Sharma and Tripathi.
-/

namespace E142MRST
open E142Sublinear

theorem no_smallCover_prime_plus_two {p : ℕ} (hp : p.Prime) (h53 : 53 ≤ p)
    (hk : ¬(p+2).Prime) : ¬SmallCover (p+2) (p*(p+1)+3) := by
  rintro ⟨B,hB,hc,hh⟩
  have hprod : p ≤ p*(p+1) := by
    simpa using Nat.mul_le_mul_left p (show 1 ≤ p+1 by omega)
  have hN : p+2-1 ≤ p*(p+1)+3 := by omega
  obtain ⟨H,hsub,hcard,hits⟩ := pad_cover hN hB hc hh
  have hcard' : H.card = p+1 := by omega
  obtain ⟨a,hseed⟩ := E142MRST41.long_singleton_seed hp h53 hk H hcard' hits
  have hfirst : a ∈ H := by simpa using hseed 0 (by omega)
  have ha := (Finset.mem_Icc.mp (hsub hfirst)).1
  have hl := (Finset.mem_Icc.mp (hsub (hseed (p/3-1) (by omega)))).2
  apply terminal_count (a:=a) (by omega : 4 ≤ p) rfl hcard'.le hits
  intro z hzr hlo hhi
  exact interior_seed_marked hp hk h53 rfl hsub hcard'.le hits ha hl hseed hzr hlo hhi

/-- For every prime p ≥ 53 for which p+2 is composite, the least interval forcing
a long monochromatic progression or a pair in a short color has length p(p+1)+3. -/
theorem w2Diagonal_prime_plus_two {p : ℕ} (hp : p.Prime) (h53 : 53 ≤ p)
    (hk : ¬(p+2).Prime) : w2Diagonal (p+2) = p*(p+1)+3 := by
  rw [w2Diagonal_eq_mixedThreshold (by omega)]
  apply Nat.le_antisymm _ (prime_threshold_lower hp)
  exact (mixedThreshold_le_iff_no_smallCover (by omega)).mpr
    (no_smallCover_prime_plus_two hp h53 hk)

end E142MRST
