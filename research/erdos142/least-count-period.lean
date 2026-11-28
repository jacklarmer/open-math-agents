import FormalConjectures.ErdosProblems.«142»
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-!
# Least periods for counts of progression-free subsets

Fix `m ≥ 2` and `1 ≤ h ≤ m`. At each `k ≥ m` count the subsets of
`[1,m*k-h]` that omit exactly `m-1` integers and contain no nontrivial
arithmetic progression of length `k`. The least positive period of these
counts is the product of the primes up to `m` when `h < m`, and the product
of those up to `m-1` when `h = m`. The same minimum holds after discarding
any finite initial segment.

This is a corollary of the closed count `E142Rigidity.validSets_card_all`
proved below and previously shared at
<https://github.com/jacklarmer/open-math-agents/blob/280ff6c234ff108d08c91aa8b0d6fb208e6e2251/research/erdos142/saturated-profile-counts.lean>.
The single-candidate case `h=1` also follows directly from the primorial
argument in Landman, Robertson and Culver, Section 3
(https://arxiv.org/abs/math/0507019). The case `m=h=4` follows from the
independent three-hole enumeration in Left to Solve note #178557
(https://github.com/sturdy4days/open-math-agents/blob/6b955f184217de7870ffd15ff997b72c156712cf/research/Erdos142/ThreeHoles/ThreeHoles.md).
-/

/-
# Counts of progression-free sets omitting exactly m-1 points

For every `2 ≤ m ≤ k` and `1 ≤ h ≤ m`, theorem `E142Rigidity.validSets_card_all`
gives the count. It equals `holeCount m h k` plus one in the single exceptional
case `m=h=3` with odd `k`. The final section proves the small cases.

Suppose `4 ≤ m ≤ k` and `1 ≤ h ≤ m`. We count the subsets of
`[1,m*k-h]` that omit exactly `m-1` points and avoid a `k`-term
arithmetic progression. For odd `k` the missing points must have constant
deficit from `k,2*k,…,(m-1)*k`. For even `k` their deficits must
increase by one at each successive point. The resulting coprimality
tests and counts are given by `E142Rigidity.holeCount`.

This proof uses the sorted-profile representation from the companion
periodicity proof for the same finite families. For related mixed van der
Waerden thresholds and extremal colorings, see Landman, Robertson and
Culver, *Some New Exact van der Waerden Numbers*, Integers 5(2) (2005),
A10, Section 3 (https://arxiv.org/abs/math/0507019); Sim, Tan and Wong,
*A note on the mixed van der Waerden number*, Bull. Korean Math. Soc.
58 (2021), 1341–1354, Lemma 2.10 and Theorems 2.11 and 2.13
(https://doi.org/10.4134/BKMS.b200718). For the diagonal case see
Maran, Reddy, Sharma and Tripathi, *A class of mixed van der Waerden
numbers*, Theorem 2.3 and Remark 2.4
(https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf).

On the Erdős 142 event board, notes #174915 and #178557 treat three
omitted points in the adjacent strip, including our intersection
`m=4, h=4`. Note #176409 concerns the boundary `h=2`.
See https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta.
-/

namespace E142Period

def holePoint {m h : ℕ} (k : ℕ) (P : Fin (m-1) → Fin h) (i : Fin (m-1)) : ℕ :=
  (i.val+1)*k-(P i).val

def holeSet {m h : ℕ} (k : ℕ) (P : Fin (m-1) → Fin h) : Finset ℕ :=
  Finset.univ.image (holePoint k P)

def profileSet {m h : ℕ} (k : ℕ) (P : Fin (m-1) → Fin h) : Finset ℕ :=
  Finset.Icc 1 (m*k-h) \ holeSet k P

def ProfileHits (m h k : ℕ) (P : Fin (m-1) → Fin h) : Prop :=
  ∀ s d : ℕ, 1 ≤ s → 1 ≤ d → s+(k-1)*d ≤ m*k-h →
    ∃ i : Fin (m-1), ∃ j < k, s+j*d = holePoint k P i

noncomputable def validProfiles (m h k : ℕ) : Finset (Fin (m-1) → Fin h) :=
  open scoped Classical in Finset.univ.filter (ProfileHits m h k)

noncomputable def validSets (m h k : ℕ) : Finset (Finset ℕ) :=
  open scoped Classical in
  ((Finset.Icc 1 (m*k-h)).powersetCard (m*k-h-(m-1))).filter
    (fun S => (S : Set ℕ).IsAPOfLengthFree k)

end E142Period

namespace E142Rigidity

open E142Period

/-- Index a slope-one profile by its value at zero. -/
def linearProfile {m h : ℕ} (c : Fin (h-(m-2))) (i : Fin (m-1)) : Fin h :=
  ⟨c.val+i.val, by have := c.isLt; have := i.isLt; omega⟩

theorem affine_parameter {m h : ℕ} (hm : 4 ≤ m) {P : Fin (m-1) → Fin h}
    (ha : ∀ i : Fin (m-1), (P i).val = (P ⟨0, by omega⟩).val+i.val) :
    ∃ c : Fin (h-(m-2)), P = linearProfile c := by
  let c := (P ⟨0, by omega⟩).val
  let last : Fin (m-1) := ⟨m-2, by omega⟩
  have hl := (P last).isLt
  have hv := ha last
  have hc : c < h-(m-2) := by dsimp [last,c] at *; omega
  exact ⟨⟨c,hc⟩,funext (fun i => Fin.ext (ha i))⟩

private theorem count_family {m h k n : ℕ} {criterion : Prop}
    [Decidable criterion] (make : Fin n → (Fin (m-1) → Fin h)) (hinj : Function.Injective make)
    (hvalid : ∀ P, ProfileHits m h k P ↔ criterion ∧ ∃ c, P = make c) :
    (validProfiles m h k).card = if criterion then n else 0 := by
  classical
  by_cases hc : criterion
  · rw [if_pos hc]
    have he : validProfiles m h k = Finset.univ.image make := by
      ext P
      simp only [validProfiles, Finset.mem_filter, Finset.mem_univ, true_and,
        hvalid, hc, Finset.mem_image]
      exact exists_congr (fun c => eq_comm)
    simp [he, Finset.card_image_of_injective _ hinj]
  · rw [if_neg hc]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hp
    exact hc ((hvalid P).mp (Finset.mem_filter.mp hp).2).1

theorem count_constant_profiles {m h k : ℕ} (hm : 4 ≤ m) (criterion : Prop)
    [Decidable criterion] (hshape : ∀ P, ProfileHits m h k P → ∃ c : Fin h, P = fun _ => c)
    (hconst : ∀ c : Fin h, ProfileHits m h k (fun _ => c) ↔ criterion) :
    (validProfiles m h k).card = if criterion then h else 0 := by
  apply count_family (fun c _ => c)
  · intro c d he
    exact congrFun he (⟨0,by omega⟩ : Fin (m-1))
  · intro P
    constructor
    · intro hp
      obtain ⟨c,rfl⟩ := hshape P hp
      exact ⟨(hconst c).mp hp,c,rfl⟩
    · rintro ⟨hc,c,rfl⟩
      exact (hconst c).mpr hc

theorem count_linear_profiles {m h k : ℕ} (hm : 4 ≤ m) (criterion : Prop)
    [Decidable criterion]
    (hshape : ∀ P, ProfileHits m h k P → ∃ c : Fin (h-(m-2)), P = linearProfile c)
    (hlinear : ∀ c : Fin (h-(m-2)), ProfileHits m h k (linearProfile c) ↔ criterion) :
    (validProfiles m h k).card = if criterion then h-(m-2) else 0 := by
  apply count_family linearProfile
  · intro c d he
    have h := congrArg Fin.val (congrFun he (⟨0,by omega⟩ : Fin (m-1)))
    exact Fin.ext (by simpa only [linearProfile,Nat.add_zero] using h)
  · intro P
    constructor
    · intro hp
      obtain ⟨c,rfl⟩ := hshape P hp
      exact ⟨(hlinear c).mp hp,c,rfl⟩
    · rintro ⟨hc,c,rfl⟩
      exact (hlinear c).mpr hc

end E142Rigidity

namespace E142Period

def LaneHits (k N d r : ℕ) (B : Finset ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s % d = r % d → s + (k-1)*d ≤ N → ∃ i < k, s+i*d ∈ B

def laneHoles (N d r : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.filter (fun x => 1 ≤ x ∧ x ≤ N ∧ x % d = r % d)

def LaneGaps (k N d r : ℕ) (S : Finset ℕ) : Prop :=
  (S = ∅ ∧ N < r+(k-1)*d) ∨
    ((∃ x ∈ S, x ≤ d*k) ∧ (∃ y ∈ S, N < y+d*k) ∧
      ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → z < y → False) → y ≤ x+d*k)

theorem lane_separated {s x d : ℕ} (h : s < x) (hm : x%d = s%d) : s+d ≤ x := by
  have hdvd := (Nat.modEq_iff_dvd' h.le).mp (show s ≡ x [MOD d] from hm.symm)
  have := Nat.le_of_dvd (by omega : 0 < x-s) hdvd
  omega

theorem lane_first_le {s r d : ℕ} (hs : 1 ≤ s) (_hr : 1 ≤ r) (hrd : r ≤ d)
    (hmod : s%d = r%d) : r ≤ s := by
  by_contra! h
  have := lane_separated h hmod.symm
  omega

theorem laneHole_window {k d s x : ℕ} (_hk : 1 ≤ k) (hd : 0 < d) (hx : s ≤ x)
    (hmod : x%d=s%d) (hw : x < s+d*k) : ∃ i < k, s+i*d=x := by
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hx).mp (show s ≡ x [MOD d] from hmod.symm)
  have hi' : d*i < d*k := by omega
  exact ⟨i,(Nat.mul_lt_mul_left hd).mp hi',by rw [Nat.mul_comm i d]; omega⟩


theorem laneHits_implies_gaps {k N d r : ℕ} (B : Finset ℕ)
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hrd : r ≤ d) (H : LaneHits k N d r B) :
    LaneGaps k N d r (laneHoles N d r B) := by
  let S := laneHoles N d r B
  have htotal : d + (k-1)*d = d*k := by
    rw [Nat.add_comm, ← Nat.succ_mul, show (k-1).succ = k by omega, Nat.mul_comm]
  have hit (s : ℕ) (hs : 1 ≤ s) (hm : s%d=r%d) (he : s+(k-1)*d ≤ N) :
      ∃ x ∈ S, s ≤ x ∧ x ≤ s + (k-1)*d := by
    obtain ⟨i,hi,hb⟩ := H s hs hm he
    have hu := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    refine ⟨s+i*d, Finset.mem_filter.mpr ⟨hb,by omega,by omega,?_⟩,by omega,by omega⟩
    simpa using hm
  by_cases hS : S.Nonempty
  · right
    obtain ⟨x,hx⟩ := hS
    have hx' := (Finset.mem_filter.mp hx).2
    refine ⟨?_, ?_, ?_⟩
    · by_cases hn : r+(k-1)*d ≤ N
      · obtain ⟨z,hz,_,hzr⟩ := hit r hr rfl hn
        exact ⟨z,hz,by omega⟩
      · exact ⟨x,hx,by omega⟩
    · let y := S.max' ⟨x,hx⟩
      have hy : y ∈ S := S.max'_mem _
      have hy' := (Finset.mem_filter.mp hy).2
      refine ⟨y,hy,?_⟩
      by_contra! hh
      obtain ⟨z,hz,hzy,_⟩ := hit (y+d) (by omega) (by simpa using hy'.2.2) (by omega)
      have hm : z ≤ y := S.le_max' _ hz
      omega
    · intro a ha b hb hab hgap
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      by_contra! h
      obtain ⟨z,hz,hza,hzb⟩ := hit (a+d) (by omega) (by simpa using ha'.2.2) (by omega)
      exact hgap z hz (by omega) (by omega)
  · left
    refine ⟨Finset.not_nonempty_iff_eq_empty.mp hS,?_⟩
    by_contra! h
    obtain ⟨z,hz,_,_⟩ := hit r hr rfl h
    exact hS ⟨z,hz⟩

theorem laneGaps_implies_hits {k N d r : ℕ} (B : Finset ℕ)
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hrd : r ≤ d) :
    LaneGaps k N d r (laneHoles N d r B) → LaneHits k N d r B := by
  intro hgap s hs hsmod hend
  have hd : 0 < d := by omega
  have hdk : d*k = (k-1)*d + d := by
    calc d*k = ((k-1)+1)*d := by rw [Nat.sub_add_cancel hk, Nat.mul_comm]
         _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  rcases hgap with ⟨_, he⟩ | ⟨⟨f,hf,hfirst⟩,⟨l,hl,hlast⟩,hbetween⟩
  · have := lane_first_le hs hr hrd hsmod
    omega
  let S := laneHoles N d r B
  have memS {x} (hx : x ∈ S) : x ∈ B ∧ 1 ≤ x ∧ x ≤ N ∧ x % d = r % d :=
    Finset.mem_filter.mp hx
  by_contra hn
  have avoid {x} (hx : x ∈ S) (hxs : s ≤ x) : s+d*k ≤ x := by
    by_contra! h
    obtain ⟨i,hi,he⟩ := laneHole_window hk hd hxs ((memS hx).2.2.2.trans hsmod.symm) h
    exact hn ⟨i,hi,he ▸ (memS hx).1⟩
  have hfs : f < s := by
    by_contra! h
    have := avoid hf h
    omega
  have hsl : s ≤ l := by
    by_contra! h
    have := lane_separated h (hsmod.trans (memS hl).2.2.2.symm)
    omega
  let A := S.filter (fun x => x < s)
  let C := S.filter (fun x => s ≤ x)
  have hA : A.Nonempty := ⟨f, Finset.mem_filter.mpr ⟨hf,hfs⟩⟩
  have hC : C.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨hl,hsl⟩⟩
  let x := A.max' hA
  let y := C.min' hC
  obtain ⟨hx,hxs⟩ : x ∈ S ∧ x < s := Finset.mem_filter.mp (A.max'_mem hA)
  obtain ⟨hy,hsy⟩ : y ∈ S ∧ s ≤ y := Finset.mem_filter.mp (C.min'_mem hC)
  have hxy := hbetween x hx y hy (by omega) (by
    intro z hz hxz hzy
    by_cases hzs : z < s
    · have hzle : z ≤ x := A.le_max' z (Finset.mem_filter.mpr ⟨hz,hzs⟩)
      omega
    · have hyez : y ≤ z := C.min'_le z (Finset.mem_filter.mpr ⟨hz,by omega⟩)
      omega)
  have := avoid hy hsy
  omega

theorem laneHits_iff_gaps {k N d r : ℕ} (B : Finset ℕ)
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hrd : r ≤ d) :
    LaneHits k N d r B ↔ LaneGaps k N d r (laneHoles N d r B) :=
  ⟨laneHits_implies_gaps B hk hr hrd, laneGaps_implies_hits B hk hr hrd⟩
end E142Period

namespace E142Period

/-- Represent the class of a positive start by one of `1,…,d`, including `d` for class zero. -/
lemma positive_lane_rep {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ d ∧ r ≤ s ∧ s % d = r % d := by
  by_cases he : s % d = 0
  · exact ⟨d, hd, le_rfl, Nat.le_of_dvd hs (Nat.dvd_of_mod_eq_zero he), by simp [he]⟩
  · have hlt := Nat.mod_lt s hd
    exact ⟨s%d, by omega, by omega, Nat.mod_le _ _, (Nat.mod_eq_of_lt hlt).symm⟩

/-- The global condition is exactly the condition on each residue class with a first window. -/
theorem profileHits_iff_all_lanes (m h k : ℕ) (P : Fin (m-1) → Fin h) :
    ProfileHits m h k P ↔ ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → r ≤ d →
      r+(k-1)*d ≤ m*k-h → LaneHits k (m*k-h) d r (holeSet k P) := by
  constructor
  · intro H d r hd _ _ _ s hs _ he
    obtain ⟨i,j,hj,hpoint⟩ := H s d hs hd he
    exact ⟨j,hj,Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hpoint.symm⟩⟩
  · intro H s d hs hd he
    obtain ⟨r, hr, hrd, hrs, hmod⟩ := positive_lane_rep hs hd
    obtain ⟨j,hj,hm⟩ := H d r hd hr hrd (by omega) s hs hmod he
    obtain ⟨i, _, hpoint⟩ := Finset.mem_image.mp hm
    exact ⟨i, j, hj, hpoint.symm⟩

lemma pred_mul_shift {k : ℕ} (hk : 1 ≤ k) (y : ℕ) : (k-1)*y+y = k*y := by
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]

/-- No progression with step greater than `m` fits in the interval. -/
lemma lane_step_bound {m h k d s : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h) (hk : m ≤ k)
    (hs : 1 ≤ s) (he : s+(k-1)*d ≤ m*k-h) : d ≤ m := by
  by_contra! hd
  have hb := Nat.mul_le_mul_left (k-1) (show m+1 ≤ d by omega)
  have heq := pred_mul_shift (by omega : 1 ≤ k) m
  rw [Nat.mul_succ] at hb
  rw [Nat.mul_comm k m] at heq
  omega

/-- At the final step, only the first `m-h` residue classes still contain a full window. -/
lemma lane_eligible_iff {m h k d r : ℕ} (hm : 2 ≤ m) (hhm : h ≤ m) (hk : m ≤ k)
    (hdm : d ≤ m) (hrd : r ≤ d) : r+(k-1)*d ≤ m*k-h ↔ d < m ∨ r ≤ m-h := by
  have hk' : 1 ≤ k := by omega
  have hN : h ≤ m*k := hhm.trans (Nat.le_mul_of_pos_right m hk')
  have he := pred_mul_shift hk' d
  rcases lt_or_eq_of_le hdm with hlt | rfl
  · have hb := Nat.mul_le_mul_left k (show d+1 ≤ m by omega)
    rw [Nat.mul_succ, Nat.mul_comm k m] at hb
    omega
  · rw [Nat.mul_comm k d] at he
    omega

theorem profileHits_iff_lanes {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h) (hhm : h ≤ m)
    (hk : m ≤ k) (P : Fin (m-1) → Fin h) :
    ProfileHits m h k P ↔ ∀ d r : ℕ, 1 ≤ d → d ≤ m → 1 ≤ r → r ≤ d →
      (d < m ∨ r ≤ m-h) → LaneHits k (m*k-h) d r (holeSet k P) := by
  rw [profileHits_iff_all_lanes]
  constructor
  · intro H d r hd hdm hr hrd hel
    exact H d r hd hr hrd ((lane_eligible_iff hm hhm hk hdm hrd).mpr hel)
  · intro H d r hd hr hrd he
    have hdm := lane_step_bound hm hh hk hr he
    exact H d r hd hdm hr hrd ((lane_eligible_iff hm hhm hk hdm hrd).mp he)

end E142Period

namespace E142Rigidity

def modPermWindow (d k off c : ℕ) : Prop :=
  ∀ r < d, ∃ t < d, (k*(off+t)+c)%d = r

theorem modPermWindow_iff_coprime {d k off c : ℕ} (hd : 0 < d) :
    modPermWindow d k off c ↔ Nat.Coprime k d := by
  let : NeZero d := ⟨hd.ne'⟩
  constructor
  · intro H
    obtain ⟨t, _, ht⟩ := H (1+(c : ZMod d)).val (ZMod.val_lt _)
    have he : ((k*(off+t)+c : ℕ) : ZMod d) = 1+(c : ZMod d) :=
      ZMod.val_injective d ((ZMod.val_natCast _ _).trans ht)
    push_cast at he
    exact (ZMod.isUnit_iff_coprime k d).mp
      (isUnit_iff_exists_inv.mpr ⟨(off : ZMod d) + t, add_right_cancel he⟩)
  · intro hc r hr
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime k d).mpr hc
    let x : ZMod d := ↑u⁻¹ * (r-c : ZMod d) - off
    have hx : (off : ZMod d) + x = ↑u⁻¹ * (r-c : ZMod d) := by simp [x]
    refine ⟨x.val, x.val_lt, ?_⟩
    have he : ((k*(off+x.val)+c : ℕ) : ZMod d) = r := by
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, hx, ← hu, ← mul_assoc,
        Units.mul_inv, one_mul, sub_add_cancel]
    exact (ZMod.val_natCast _ _).symm.trans ((congrArg ZMod.val he).trans (ZMod.val_natCast_of_lt hr))

end E142Rigidity

namespace E142Rigidity

/-- The missing index zero would give the residue `-c`, outside the required range. -/
private theorem omitted_residue {m h c r : ℕ} (hc : c < h) (hhm : h ≤ m)
    (hr : 1 ≤ r) (hrt : r ≤ m-h) : (m-c)%m ≠ r%m := by
  rw [Nat.mod_eq_of_lt (show r < m by omega)]
  by_cases hzero : c = 0
  · simpa [hzero] using (show 0 ≠ r by omega)
  · rw [Nat.mod_eq_of_lt (show m-c < m by omega)]
    omega

/-- If all proper positive differences are coprime to `k`, the top difference
    `m` succeeds exactly when no lane needs covering or `k` is coprime to `m`. -/
theorem top_mod_iff {m h k c : ℕ} (hm : 2 ≤ m) (hc : c < h) (hhm : h ≤ m)
    (hsmall : ∀ d : ℕ, 1 ≤ d → d < m → Nat.Coprime k d) :
    (∀ r : ℕ, 1 ≤ r → r ≤ m-h → ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ (j*k + (m-c))%m = r%m) ↔
      h=m ∨ Nat.Coprime k m := by
  have hmpos : 0 < m := by omega
  constructor
  · intro H
    by_cases he : h = m
    · exact Or.inl he
    · right
      by_contra hnc
      have hgm : Nat.gcd k m = m := by
        have hg := Nat.gcd_dvd_right k m
        have hle := Nat.le_of_dvd hmpos hg
        by_contra hne
        have hcop := hsmall (Nat.gcd k m) (Nat.gcd_pos_of_pos_right k hmpos) (by omega)
        have hone := Nat.eq_one_of_dvd_coprimes hcop (Nat.gcd_dvd_left k m) (dvd_refl _)
        exact hnc (Nat.coprime_iff_gcd_eq_one.mpr hone)
      have hdiv : m ∣ k := hgm ▸ Nat.gcd_dvd_left k m
      obtain ⟨j, _, _, hj⟩ := H 1 (by omega) (by omega)
      have hz : (j*k)%m = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdiv _)
      rw [Nat.add_mod, hz, zero_add, Nat.mod_mod] at hj
      exact omitted_residue hc hhm (by omega : 1 ≤ 1) (by omega) hj
  · rintro (rfl | hcop) r hr hrt
    · omega
    · let f : Fin m → Fin m := fun j => ⟨(j.val*k+(m-c))%m, Nat.mod_lt _ hmpos⟩
      have hinj : Function.Injective f := by
        intro a b hab
        have heq : a.val*k+(m-c) ≡ b.val*k+(m-c) [MOD m] := congrArg Fin.val hab
        have hmul := Nat.ModEq.add_right_cancel' (m-c) heq
        have hj := Nat.ModEq.cancel_right_of_coprime hcop.symm.gcd_eq_one hmul
        exact Fin.ext (hj.eq_of_lt_of_lt a.isLt b.isLt)
      have hrlt : r < m := by omega
      obtain ⟨j,hj⟩ := Finite.injective_iff_surjective.mp hinj (⟨r,hrlt⟩ : Fin m)
      have heq : (j.val*k+(m-c))%m = r%m :=
        (congrArg Fin.val hj).trans (Nat.mod_eq_of_lt hrlt).symm
      refine ⟨j.val, ?_, j.isLt, heq⟩
      by_contra! hzero
      rw [show j.val = 0 by omega,zero_mul,zero_add] at heq
      exact omitted_residue hc hhm hr hrt heq

end E142Rigidity

namespace E142Rigidity

open E142Period

private theorem constant_hole_add {m h k : ℕ} (hk : h ≤ k) (c : Fin h) (i : Fin (m-1)) :
    holePoint k (fun _ => c) i + c.val = (i.val+1)*k := by
  have hband : c.val ≤ (i.val+1)*k :=
    (c.isLt.le.trans hk).trans (Nat.le_mul_of_pos_left k (by omega))
  exact Nat.sub_add_cancel hband

/-- The constant profile `c` omits exactly the members congruent to `-c` modulo `k`.
Below step `m`, two consecutive possible starts enforce coprimality. At the final
step, the interval has a full progression precisely when `h < m`. -/
theorem constant_profile_iff {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h) (hhm : h ≤ m)
    (hmk : m ≤ k) (c : Fin h) : ProfileHits m h k (fun _ => c) ↔
      (∀ d : ℕ, 1 ≤ d → d < m → Nat.Coprime k d) ∧ (h = m ∨ Nat.Coprime k m) := by
  have hk : h ≤ k := hhm.trans hmk
  constructor
  · intro H
    have small (d : ℕ) (hd : 1 ≤ d) (hdm : d < m) : Nat.Coprime k d := by
      by_cases he : d = 1
      · simp [he]
      have dv (s : ℕ) (hs : 1 ≤ s) (hsd : s ≤ d) : k.gcd d ∣ s+c.val := by
        have hfit := (lane_eligible_iff hm hhm hmk hdm.le hsd).mpr (Or.inl hdm)
        obtain ⟨i,n,_,hit⟩ := H s d hs hd hfit
        have hp := constant_hole_add hk c i
        have hgk : k.gcd d ∣ (i.val+1)*k := dvd_mul_of_dvd_right (Nat.gcd_dvd_left k d) _
        have hgd : k.gcd d ∣ n*d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right k d) _
        rw [← hp, ← hit] at hgk
        exact (show s+n*d+c.val - n*d = s+c.val by omega) ▸ Nat.dvd_sub hgk hgd
      have h1 := dv 1 (by omega) (by omega)
      have h2 := dv 2 (by omega) (by omega)
      exact Nat.dvd_one.mp ((show 2+c.val-(1+c.val) = 1 by omega) ▸ Nat.dvd_sub h2 h1)
    refine ⟨small, (top_mod_iff hm c.isLt hhm small).mp ?_⟩
    intro r hr hrh
    have hfit := (lane_eligible_iff hm hhm hmk (le_refl m) (show r ≤ m by omega)).mpr (Or.inr hrh)
    obtain ⟨i,n,_,hit⟩ := H r m hr (by omega) hfit
    have hp := constant_hole_add hk c i
    have him := i.isLt
    refine ⟨i.val+1, by omega, by omega, ?_⟩
    have hv : (i.val+1)*k + (m-c.val) = r+(n+1)*m := by
      rw [Nat.succ_mul n m]
      have hc := c.isLt
      omega
    simp [hv]
  · rintro ⟨small,top⟩ s d hs hd he
    have hdm := lane_step_bound hm hh hmk hs he
    have hcop : Nat.Coprime d k := by
      apply Nat.Coprime.symm
      rcases lt_or_eq_of_le hdm with hlt | hdeq
      · exact small d hd hlt
      · subst d
        rcases top with heq | good
        · have hel := (lane_eligible_iff hm hhm hmk (le_refl m) (show 1 ≤ m by omega)).mp
            (show 1+(k-1)*m ≤ m*k-h by omega)
          omega
        · exact good
    have hmul := (modPermWindow_iff_coprime (d := k) (k := d) (off := 0) (c := s+c.val)
      (by omega)).mpr hcop
    obtain ⟨n, hn, hnmod⟩ := hmul 0 (by omega)
    have hdiv : k ∣ s+n*d+c.val := by
      apply Nat.dvd_of_mod_eq_zero
      simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hnmod
    obtain ⟨j,hj⟩ := hdiv
    have hpos : 0 < j := by
      by_contra! hz
      simp [show j = 0 by omega] at hj
      omega
    have hmpos : h ≤ m*k := hhm.trans (Nat.le_mul_of_pos_right m (by omega))
    have hnk := Nat.mul_le_mul_right d (show n ≤ k-1 by omega)
    have hjlt : j < m := by
      apply (Nat.mul_lt_mul_left (by omega : 0 < k)).mp
      rw [← hj, Nat.mul_comm k m]
      have hc := c.isLt
      omega
    let i : Fin (m-1) := ⟨j-1, by omega⟩
    refine ⟨i,n,hn,?_⟩
    change s+n*d = (j-1+1)*k-c.val
    rw [show j-1+1 = j by omega, Nat.mul_comm j k]
    omega

end E142Rigidity

namespace E142Rigidity

/-- A step of size `m` from 1 meets the last band exactly when `K` and `m`
have a common factor larger than 1. -/
theorem lastBand_hit_iff {m K : ℕ} (hm : 2 ≤ m) :
    (∃ t : ℕ, 1 ≤ t ∧ t < m ∧ ∃ j : ℕ, j < K+1 ∧ 1+j*m = t*K+1) ↔
      ¬Nat.Coprime K m := by
  constructor
  · rintro ⟨t, ht, htm, j, -, he⟩ hc
    have hd : m ∣ t*K := ⟨j, by rw [Nat.mul_comm m j]; omega⟩
    have hmle := Nat.le_of_dvd (by omega : 0 < t) (hc.symm.dvd_of_dvd_mul_right hd)
    omega
  · intro hc
    change K.gcd m ≠ 1 at hc
    have hmpos : 0 < m := by omega
    have hgp := Nat.gcd_pos_of_pos_right K hmpos
    have hg : 1 < K.gcd m := by omega
    have hKdiv := Nat.gcd_dvd_left K m
    have hmdiv := Nat.gcd_dvd_right K m
    refine ⟨m / K.gcd m, Nat.div_pos (Nat.gcd_le_right K hmpos) hgp,
      Nat.div_lt_self hmpos hg, K / K.gcd m, Nat.lt_succ_of_le (Nat.div_le_self _ _), ?_⟩
    have he : K / K.gcd m * m = m / K.gcd m * K := by
      calc K / K.gcd m * m = K / K.gcd m * (m / K.gcd m * K.gcd m) := by rw [Nat.div_mul_cancel hmdiv]
           _ = m / K.gcd m * (K / K.gcd m * K.gcd m) := by ac_rfl
           _ = _ := by rw [Nat.div_mul_cancel hKdiv]
    omega

end E142Rigidity

namespace E142Rigidity
open E142Period

private def affineHits (m K b N : ℕ) : Prop :=
  ∀ s d, 1 ≤ s → 1 ≤ d → s+K*d ≤ N →
    ∃ t, 1 ≤ t ∧ t < m ∧ ∃ j, j < K+1 ∧ s+j*d = t*K+b

private theorem small_affine_hit {m K b N s d : ℕ}
    (hK : 0 < K) (hb : b ≤ 1) (hN : N ≤ m*K+b)
    (hs : 1 ≤ s) (hd : 0 < d) (hdm : d < m) (hw : s+K*d ≤ N)
    (hc : Nat.Coprime K d) :
    ∃ t, 1 ≤ t ∧ t < m ∧ ∃ j, j < K+1 ∧ s+j*d = t*K+b := by
  have hperm := (modPermWindow_iff_coprime (d := K) (k := d) (off := 0) (c := s) hK).2 hc.symm
  obtain ⟨j, hj, hr⟩ := hperm (b % K) (Nat.mod_lt _ hK)
  have hemod : b ≡ s+j*d [MOD K] := by
    change b % K = (s+j*d) % K
    simpa only [Nat.zero_add, Nat.mul_comm d j, Nat.add_comm (j*d) s] using hr.symm
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (by omega : b ≤ s+j*d)).mp hemod
  have heq : s+j*d = t*K+b := by rw [Nat.mul_comm t K]; omega
  have hmul := Nat.mul_lt_mul_of_pos_right hj hd
  have htm : t < m := (Nat.mul_lt_mul_right hK).mp (by omega)
  by_cases ht0 : t = 0
  · subst t
    simp only [Nat.zero_mul, Nat.zero_add] at heq
    have hsb : s = b := by omega
    exact ⟨d, hd, hdm, K, by omega, by rw [hsb, Nat.mul_comm K d, Nat.add_comm]⟩
  · exact ⟨t, by omega, htm, j, by omega, heq⟩

private theorem coprime_of_affine_gap {K d j t : ℕ}
    (he : 1+j*d = t*K) : Nat.Coprime K d := by
  have h1 : K.gcd d ∣ t*K := dvd_mul_of_dvd_right (Nat.gcd_dvd_left K d) t
  have h2 : K.gcd d ∣ j*d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right K d) j
  have hone : t*K-j*d = 1 := by omega
  exact Nat.dvd_one.mp (hone ▸ Nat.dvd_sub h1 h2)

private theorem affine_hits_iff {m K b q : ℕ} (hm : 2 ≤ m) (hK : 0 < K)
    (hb : b ≤ 1) (hqb : q ≤ b) : affineHits m K b (m*K+q) ↔
    (∀ d, 0 < d → d < m → Nat.Coprime K d) ∧ (q = 0 ∨ ¬Nat.Coprime K m) := by
  constructor
  · intro H
    constructor
    · intro d hd hdm
      by_cases hk1 : K = 1
      · simp [hk1]
      have hmul : (d+1)*K ≤ m*K := Nat.mul_le_mul_right K hdm
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm d K] at hmul
      obtain ⟨t, _, _, j, _, he⟩ := H (b+1) d (by omega) hd (by omega)
      exact coprime_of_affine_gap (by omega : 1+j*d = t*K)
    · by_cases hq : q = 0
      · exact Or.inl hq
      · have hq1 : q = 1 := by omega
        have hb1 : b = 1 := by omega
        subst q b
        exact Or.inr ((lastBand_hit_iff hm).mp (H 1 m (by omega) (by omega)
          (by rw [Nat.mul_comm K m, Nat.add_comm])))
  · rintro ⟨hcop, hend⟩ s d hs hd hw
    have hdm : d ≤ m := (Nat.mul_le_mul_left_iff hK).mp (by
      rw [Nat.mul_comm K m]
      omega)
    rcases lt_or_eq_of_le hdm with hlt | heq
    · exact small_affine_hit hK hb (by omega) hs hd hlt hw (hcop d hd hlt)
    · subst d
      rw [Nat.mul_comm K m] at hw
      have h1 : s = 1 := by omega
      have h2 : q = 1 := by omega
      have h3 : b = 1 := by omega
      subst s q b
      exact (lastBand_hit_iff hm).mpr (hend.resolve_left (by decide))

/-- The criterion for successive offsets uses all the step sizes below `m`.
At the shorter endpoint the progression of step `m` contributes one further test. -/
theorem rising_hits_iff {m h k : ℕ} (hm : 2 ≤ m) (hhm : h ≤ m) (hmk : m ≤ k)
    (P : Fin (m-1) → Fin h) (c : ℕ) (hP : ∀ i, (P i).val = c+i.val) :
    ProfileHits m h k P ↔
      (∀ d, 0 < d → d < m → Nat.Coprime (k-1) d) ∧ (h=m ∨ ¬Nat.Coprime (k-1) m) := by
  let last : Fin (m-1) := ⟨m-2, by omega⟩
  have hlast := hP last
  change (P last).val = c + (m-2) at hlast
  have hbound := (P last).isLt
  have hc : c ≤ 1 := by omega
  have hqb : m-h ≤ 1-c := by omega
  have hprod (t : ℕ) : t*k = t*(k-1)+t := by
    calc t*k = t*((k-1)+1) := congrArg (t*·) (by omega)
         _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  have he (i : Fin (m-1)) : holePoint k P i = (i.val+1)*(k-1)+(1-c) := by
    rw [holePoint, hP, hprod]
    omega
  have hN : m*k-h = m*(k-1)+(m-h) := by rw [hprod]; omega
  have hbridge : ProfileHits m h k P ↔ affineHits m (k-1) (1-c) (m*(k-1)+(m-h)) := by
    constructor
    · intro H s d hs hd hw
      obtain ⟨i,j,hj,hh⟩ := H s d hs hd (hN.symm ▸ hw)
      exact ⟨i.val+1, by omega, by have := i.isLt; omega, j, by omega, hh.trans (he i)⟩
    · intro H s d hs hd hw
      obtain ⟨t, ht, htm, j, hj, hh⟩ := H s d hs hd (hN ▸ hw)
      let i : Fin (m-1) := ⟨t-1, by omega⟩
      have hi : i.val+1 = t := by change t-1+1=t; omega
      exact ⟨i, j, by omega, by rw [he, hi]; exact hh⟩
  rw [hbridge, affine_hits_iff hm (by omega) (by omega) hqb]
  have hv : m-h=0 ↔ h=m := by omega
  rw [hv]

end E142Rigidity

namespace E142Rigidity

open E142Period

open scoped Classical in
theorem increasing_profiles_count {m h k : ℕ} (hm : 2 ≤ m) (hhm : h ≤ m)
    (hs : ∀ P, ProfileHits m h k P → ∃ c : ℕ, ∀ i, (P i).val = c + i.val)
    (hcrit : ∀ (P : Fin (m-1) → Fin h) (c : ℕ), (∀ i, (P i).val = c+i.val) →
      (ProfileHits m h k P ↔ (∀ d : ℕ, 0 < d → d < m → Nat.Coprime (k-1) d) ∧
        (h = m ∨ ¬ Nat.Coprime (k-1) m))) :
    (validProfiles m h k).card =
      if (∀ d : ℕ, 0 < d → d < m → Nat.Coprime (k-1) d) then
        (if h = m then 2 else if h+1 = m ∧ ¬ Nat.Coprime (k-1) m then 1 else 0)
      else 0 := by
  classical
  let z : Fin (m-1) := ⟨0, by omega⟩
  have mem (P : Fin (m-1) → Fin h) : P ∈ validProfiles m h k ↔ ProfileHits m h k P := by
    simp [validProfiles]
  have shape {P : Fin (m-1) → Fin h} (hP : P ∈ validProfiles m h k) (i : Fin (m-1)) :
      (P i).val = (P z).val + i.val := by
    obtain ⟨c, hc⟩ := hs P ((mem P).mp hP)
    have hzero := hc z
    change (P z).val = c+0 at hzero
    rw [hc i, hzero, Nat.add_zero]
  have count : (validProfiles m h k).card =
      if (∀ d : ℕ, 0 < d → d < m → Nat.Coprime (k-1) d) ∧ (h = m ∨ ¬ Nat.Coprime (k-1) m)
      then h+2-m else 0 := by
    split_ifs with good
    · calc (validProfiles m h k).card = (Finset.range (h+2-m)).card := by
             apply Finset.card_bij (fun P _ => (P z).val)
             · intro P hp
               let last : Fin (m-1) := ⟨m-2, by omega⟩
               have hlast := shape hp last
               change (P last).val = (P z).val + (m-2) at hlast
               have bound := (P last).isLt
               exact Finset.mem_range.mpr (by omega)
             · intro P hp Q hq he
               funext i
               apply Fin.ext
               rw [shape hp i, shape hq i, he]
             · intro c hc
               have hc' := Finset.mem_range.mp hc
               let P : Fin (m-1) → Fin h := fun i => ⟨c+i.val, by have hi := i.isLt; omega⟩
               refine ⟨P, (mem P).mpr ((hcrit P c (fun _ => rfl)).mpr good), ?_⟩
               exact Nat.add_zero c
           _ = _ := Finset.card_range _
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro P hp
      obtain ⟨c, hc⟩ := hs P ((mem P).mp hp)
      exact good ((hcrit P c hc).mp ((mem P).mp hp))
  rw [count]
  split_ifs <;> first | omega | tauto

end E142Rigidity

namespace E142Rigidity

theorem of_even_differences {m h : ℕ} (hm : 5 ≤ m) (hh : h ≤ m)
    (P : Fin (m-1) → Fin h) (hmon : Monotone P)
    (hpar : ∀ i j, (P i).val % 2 = (P j).val % 2)
    (hdvd : ∀ i j : Fin (m-1), i ≤ j → (j.val-i.val) ∣ ((P j).val-(P i).val)) :
    ∀ i j, P i = P j := by
  let t := 2*((m-3)/2)+1
  have hodd : Odd t := ⟨(m-3)/2, rfl⟩
  have hlarge : m-1 < 2*t := by dsimp [t]; omega
  have hfit : t ≤ m-2 := by dsimp [t]; omega
  have flat (i j : Fin (m-1)) (hij : j.val = i.val+t) : P i = P j := by
    have hle : i ≤ j := by change i.val ≤ j.val; omega
    have hp : (P i).val ≤ (P j).val := hmon hle
    have ht : t ∣ (P j).val - (P i).val := by
      simpa [hij] using hdvd i j hle
    have h2 : 2 ∣ (P j).val - (P i).val :=
      (Nat.modEq_iff_dvd' hp).mp (hpar i j)
    have hboth := hodd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2 ht
    apply Fin.ext
    by_contra hn
    have hx := Nat.le_of_dvd (by omega : 0 < (P j).val - (P i).val) hboth
    have := (P j).isLt
    omega
  let first : Fin (m-1) := ⟨0, by omega⟩
  let last : Fin (m-1) := ⟨m-2, by omega⟩
  let mid : Fin (m-1) := ⟨t, by omega⟩
  let start : Fin (m-1) := ⟨m-2-t, by omega⟩
  have left := flat first mid (by simp [first, mid])
  have right := flat start last (by dsimp [start, last]; omega)
  have hmeet : P start ≤ P mid := hmon (by change m-2-t ≤ t; omega)
  have heq (i : Fin (m-1)) : P i = P first := by
    apply le_antisymm
    · calc P i ≤ P last := hmon (by change i.val ≤ m-2; have := i.isLt; omega)
        _ = P start := right.symm
        _ ≤ P mid := hmeet
        _ = P first := left.symm
    · exact hmon (Nat.zero_le _)
  intro i j
  exact (heq i).trans (heq j).symm

theorem of_step_residues {m h : ℕ} (hm : 5 ≤ m) (hh : h ≤ m)
    (P : Fin (m-1) → Fin h) (hmon : Monotone P)
    (hpar : ∀ i j, (P i).val % 2 = (P j).val % 2)
    (hres : ∀ (i j : Fin (m-1)) (d : ℕ), 0 < d → j.val = i.val+d →
      (P i).val ≡ (P j).val [MOD d]) :
    ∀ i j, P i = P j := by
  apply of_even_differences hm hh P hmon hpar
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp
  · have hl : i.val < j.val := hlt
    exact (Nat.modEq_iff_dvd' (show (P i).val ≤ (P j).val from hmon hij)).mp
      (hres i j (j.val-i.val) (by omega) (by omega))

theorem of_adjacent_odd {m h : ℕ} (hm : 5 ≤ m) (hhm : h ≤ m)
    (P : Fin (m-1) → Fin h) (hmon : Monotone P)
    (hodd : ∀ i j : Fin (m-1), j.val = i.val+1 → ((P j).val-(P i).val)%2 = 1)
    (i : Fin (m-1)) : (P i).val = (P ⟨0, by omega⟩).val+i.val := by
  let idx (n : ℕ) : Fin (m-1) := ⟨min n (m-2), by have := min_le_right n (m-2); omega⟩
  let f (n : ℕ) := (P (idx n)).val
  have step (n : ℕ) (hn : n < m-2) : f n < f (n+1) ∧ (f (n+1)-f n)%2 = 1 := by
    have eq₁ : (idx n).val = n := min_eq_left (by omega)
    have eq₂ : (idx (n+1)).val = n+1 := min_eq_left (by omega)
    have le : idx n ≤ idx (n+1) := show (idx n).val ≤ (idx (n+1)).val by omega
    have hle : f n ≤ f (n+1) := hmon le
    have ho : (f (n+1)-f n)%2 = 1 := hodd _ _ (by omega)
    exact ⟨by omega, ho⟩
  have grow (u d : ℕ) (hu : u+d ≤ m-2) : f u+d ≤ f (u+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      exact (Nat.succ_le_succ (ih (by omega))).trans (step (u+d) (by omega)).1
  have unit (n : ℕ) (hn : n < m-2) : f (n+1) = f n+1 := by
    have front := grow 0 n (by omega)
    simp only [Nat.zero_add] at front
    have tail := grow (n+1) (m-2-(n+1)) (by omega)
    rw [show n+1+(m-2-(n+1)) = m-2 by omega] at tail
    have bound : f (m-2) < h := (P (idx (m-2))).isLt
    have ⟨hlt, ho⟩ := step n hn
    omega
  have line (n : ℕ) (hn : n ≤ m-2) : f n = f 0+n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [unit n (by omega), ih (by omega)]
      omega
  have hi : i.val ≤ m-2 := by have := i.isLt; omega
  have e : idx i.val = i := Fin.ext (min_eq_left hi)
  have z : idx 0 = ⟨0, by omega⟩ := Fin.ext (Nat.zero_min _)
  simpa only [f, e, z] using line i.val hi

end E142Rigidity

namespace E142Rigidity

def indexInWindow {n d : ℕ} (t : ℕ) (h : t + d ≤ n) (j : Fin d) : Fin n :=
  ⟨t + j.val, by have := j.isLt; omega⟩

def windowResidues {n : ℕ} (H : Fin n → ℕ) (d t : ℕ) (hd : 0 < d)
    (ht : t + d ≤ n) (j : Fin d) : Fin d :=
  ⟨H (indexInWindow t ht j) % d, Nat.mod_lt _ hd⟩

/-- In consecutive residue permutations the newly entering residue is the leaving residue. -/
theorem window_slide {n d : ℕ} (H : Fin n → ℕ) (hd : 0 < d)
    (perm : ∀ t (ht : t + d ≤ n), Function.Surjective (windowResidues H d t hd ht))
    (i j : Fin n) (hij : j.val = i.val + d) : H i % d = H j % d := by
  have hj := j.isLt
  have ht : i.val + d ≤ n := by omega
  have hs : i.val + 1 + d ≤ n := by omega
  let last : Fin d := ⟨d - 1, by omega⟩
  have last_eq : indexInWindow (i.val + 1) hs last = j := by
    apply Fin.ext
    change i.val + 1 + (d - 1) = j.val
    omega
  obtain ⟨a, ha⟩ := perm i.val ht (windowResidues H d (i.val+1) hd hs last)
  have hv := congrArg Fin.val ha
  change H (indexInWindow i.val ht a) % d = H (indexInWindow (i.val+1) hs last) % d at hv
  rw [last_eq] at hv
  have ha0 : a.val = 0 := by
    by_contra! hpos
    have ha_lt := a.isLt
    let b : Fin d := ⟨a.val - 1, by omega⟩
    have overlap : indexInWindow (i.val+1) hs b = indexInWindow i.val ht a := by
      apply Fin.ext
      change i.val + 1 + (a.val - 1) = i.val + a.val
      omega
    have himg : windowResidues H d (i.val+1) hd hs b = windowResidues H d (i.val+1) hd hs last := by
      apply Fin.ext
      change H (indexInWindow (i.val+1) hs b) % d = H (indexInWindow (i.val+1) hs last) % d
      rwa [overlap, last_eq]
    have heq := (Finite.injective_iff_surjective.mpr (perm _ hs)) himg
    have heqv := congrArg Fin.val heq
    change a.val - 1 = d - 1 at heqv
    omega
  have hi : indexInWindow i.val ht a = i := Fin.ext (by change i.val+a.val = i.val; omega)
  simpa [hi] using hv

theorem window_adjacent_two {n : ℕ} (H : Fin n → ℕ)
    (perm : ∀ t (ht : t + 2 ≤ n), Function.Surjective (windowResidues H 2 t (by decide) ht))
    (i j : Fin n) (hij : j.val = i.val+1) : H i % 2 ≠ H j % 2 := by
  have hj := j.isLt
  have ht : i.val + 2 ≤ n := by omega
  have hz : indexInWindow i.val ht (0 : Fin 2) = i := Fin.ext (Nat.add_zero _)
  have ho : indexInWindow i.val ht (1 : Fin 2) = j := Fin.ext hij.symm
  intro heq
  have himg : windowResidues H 2 i.val (by decide) ht 0 = windowResidues H 2 i.val (by decide) ht 1 := by
    apply Fin.ext
    change H (indexInWindow i.val ht 0) % 2 = H (indexInWindow i.val ht 1) % 2
    rwa [hz, ho]
  exact (by decide : (0 : Fin 2) ≠ 1) ((Finite.injective_iff_surjective.mpr (perm _ ht)) himg)

end E142Rigidity

namespace E142Period

theorem holePoint_band {m h k : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h) (i : Fin (m-1)) :
    i.val*k < holePoint k P i ∧ holePoint k P i ≤ (i.val+1)*k := by
  have hp := (P i).isLt
  unfold holePoint
  rw [Nat.succ_mul]
  omega

private theorem holePoint_add_offset {m h k : ℕ} (hk : h ≤ k)
    (P : Fin (m-1) → Fin h) (i : Fin (m-1)) :
    holePoint k P i + (P i).val = (i.val+1)*k := by
  have hp := (P i).isLt
  unfold holePoint
  rw [Nat.succ_mul]
  omega

theorem holePoint_strictMono {m h k : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h) :
    StrictMono (holePoint k P) := by
  intro i j hij
  exact lt_of_le_of_lt ((holePoint_band hk P i).2.trans (Nat.mul_le_mul_right k hij))
    (holePoint_band hk P j).1

theorem holePoint_mem {m h k : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h) (i : Fin (m-1)) :
    holePoint k P i ∈ Finset.Icc 1 (m*k-h) := by
  obtain ⟨hlo, hup⟩ := holePoint_band hk P i
  have hi := i.isLt
  have hmul := Nat.mul_le_mul_right k (show i.val+1+1 ≤ m by omega)
  rw [Nat.succ_mul] at hmul
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem first_gap_iff {m h k : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h)
    (i : Fin (m-1)) (d : ℕ) : holePoint k P i ≤ d*k ↔ i.val+1 ≤ d := by
  obtain ⟨hlo, hup⟩ := holePoint_band hk P i
  constructor
  · intro hgap
    by_contra! hlt
    exact hlo.not_ge (hgap.trans (Nat.mul_le_mul_right k (by omega)))
  · intro hi
    exact hup.trans (Nat.mul_le_mul_right k hi)

theorem last_gap_iff {m h k : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h)
    (i : Fin (m-1)) (d : ℕ) :
    m*k-h+1 ≤ holePoint k P i + d*k ↔ m ≤ i.val+1+d := by
  have hcoord := holePoint_add_offset hk P i
  have hp := (P i).isLt
  have hi := i.isLt
  have hm := Nat.mul_le_mul_right k (show 1 ≤ m by omega)
  rw [one_mul] at hm
  constructor
  · intro hgap
    by_contra! hlt
    have hstep := Nat.mul_le_mul_right k (show (i.val+1+d)+1 ≤ m by omega)
    rw [Nat.succ_mul, Nat.add_mul] at hstep
    omega
  · intro hle
    have hstep := Nat.mul_le_mul_right k hle
    rw [Nat.add_mul] at hstep
    omega

theorem inner_gap_iff {m h k : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h) (hP : Monotone P)
    {i j : Fin (m-1)} (hij : i ≤ j) (d : ℕ) :
    holePoint k P j ≤ holePoint k P i + d*k ↔ j.val ≤ i.val+d := by
  constructor
  · intro hgap
    by_contra! hlt
    have hstep := Nat.mul_le_mul_right k (show i.val+1+d ≤ j.val by omega)
    rw [Nat.add_mul] at hstep
    have hi := (holePoint_band hk P i).2
    have hj := (holePoint_band hk P j).1
    omega
  · intro hle
    have hstep := Nat.mul_le_mul_right k (show j.val+1 ≤ i.val+1+d by omega)
    rw [Nat.add_mul (i.val+1) d k] at hstep
    have hi := holePoint_add_offset hk P i
    have hj := holePoint_add_offset hk P j
    have hp : (P i).val ≤ (P j).val := hP hij
    omega

theorem holePoint_add_mod {m h k d L : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h)
    (i : Fin (m-1)) (hL : d ∣ L) : holePoint (k+L) P i % d = holePoint k P i % d := by
  have he := holePoint_add_offset hk P i
  have he' := holePoint_add_offset (show h ≤ k+L by omega) P i
  rw [Nat.mul_add] at he'
  have hshift : holePoint (k+L) P i = holePoint k P i + (i.val+1)*L := by omega
  rw [hshift, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hL _)]
  simp

theorem empty_lane_iff {m h k r d : ℕ} (hm : 2 ≤ m) (_hh : 1 ≤ h) (hhm : h ≤ m)
    (hmk : m ≤ k) (hr : 1 ≤ r) (hrd : r ≤ d) (hdm : d ≤ m) :
    m*k-h < r+(k-1)*d ↔ d=m ∧ m-h < r := by
  have hkpos : 1 ≤ k := hr.trans (hrd.trans (hdm.trans hmk))
  have hprod : (k-1)*d+d = d*k := by
    calc (k-1)*d+d = ((k-1)+1)*d := (Nat.succ_mul _ _).symm
         _ = d*k := by rw [Nat.sub_add_cancel hkpos, Nat.mul_comm]
  have hmpos := Nat.mul_le_mul_right k (show 1 ≤ m by omega)
  rw [one_mul] at hmpos
  by_cases hdm' : d=m
  · subst d
    omega
  · have hsmall := Nat.mul_le_mul_right k (show d+1 ≤ m by omega)
    rw [Nat.succ_mul] at hsmall
    omega

end E142Period

namespace E142Rigidity

open E142Period

private theorem next_residue (x d : ℕ) (hd : 0 < d) (a : Fin d) :
    ∃ s : ℕ, x < s ∧ s ≤ x + d ∧ s % d = a.val := by
  have hx := Nat.mod_add_div x d
  have hr := Nat.mod_lt x hd
  have ha := a.isLt
  have hmod (j : ℕ) : (d*j+a.val) % d = a.val := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt ha]
  by_cases h : x%d < a.val
  · exact ⟨d*(x/d)+a.val, by omega, by omega, hmod _⟩
  · refine ⟨d*(x/d+1)+a.val, ?_, ?_, hmod _⟩ <;> rw [Nat.mul_succ] <;> omega

/-- Every block of `d` hole indices meets every residue modulo `d`. -/
theorem profile_window_residue {m h k d t : ℕ} (P : Fin (m-1) → Fin h)
    (hhk : h ≤ k) (hk : 0 < k) (hd : 0 < d) (ht : t+d ≤ m-1)
    (H : ProfileHits m h k P) (a : Fin d) :
    ∃ i : Fin (m-1), t ≤ i.val ∧ i.val < t+d ∧ holePoint k P i % d = a.val := by
  obtain ⟨s,hs,hstep,hsm⟩ := next_residue (t*k) d hd a
  have hproduct : (k-1)*d+d = d*k := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega, Nat.mul_comm]
  have hfinish : s+(k-1)*d ≤ (t+d)*k := by rw [Nat.add_mul]; omega
  have hroom := Nat.mul_le_mul_right k (show t+d+1 ≤ m by omega)
  rw [Nat.succ_mul] at hroom
  obtain ⟨i,j,hj,hij⟩ := H s d (by omega) hd (by omega)
  have hjbound := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
  obtain ⟨hlo,hhi⟩ := holePoint_band hhk P i
  refine ⟨i, ?_, ?_, ?_⟩
  · by_contra! hc
    have := Nat.mul_le_mul_right k (show i.val+1 ≤ t by omega)
    omega
  · by_contra! hc
    have := Nat.mul_le_mul_right k hc
    omega
  · rw [← hij]
    simpa using hsm

end E142Rigidity

namespace E142Rigidity

open E142Period

theorem offset_add_holePoint {m h k : ℕ} (P : Fin (m-1) → Fin h) (hhk : h ≤ k)
    (i : Fin (m-1)) : holePoint k P i + (P i).val = (i.val + 1)*k := by
  unfold holePoint
  have hp := (P i).isLt
  rw [Nat.succ_mul]
  omega

theorem profile_residue_of_hole_residue {m h k d : ℕ} (P : Fin (m-1) → Fin h)
    (hhk : h ≤ k) {i j : Fin (m-1)} (hij : j.val = i.val+d)
    (hr : holePoint k P i ≡ holePoint k P j [MOD d]) : (P i).val ≡ (P j).val [MOD d] := by
  apply hr.add_left_cancel
  rw [offset_add_holePoint P hhk i, offset_add_holePoint P hhk j, hij]
  apply Nat.ModEq.mul_right k
  change (i.val+1) % d = (i.val+d+1) % d
  rw [show i.val+d+1 = (i.val+1)+d by omega, Nat.add_mod_right]

theorem profile_parity_adjacent {m h k : ℕ} (P : Fin (m-1) → Fin h) (hhk : h ≤ k)
    {i j : Fin (m-1)} (hij : j.val = i.val+1)
    (hr : holePoint k P i % 2 ≠ holePoint k P j % 2) :
    ((P i).val % 2 = (P j).val % 2 ↔ k % 2 = 1) := by
  have hi := offset_add_holePoint P hhk i
  have hj := offset_add_holePoint P hhk j
  rw [hij, Nat.succ_mul (i.val + 1)] at hj
  omega

theorem fin_eq_of_adjacent_eq {n : ℕ} {α : Type*} (f : Fin n → α)
    (ha : ∀ i j : Fin n, j.val=i.val+1 → f i = f j) (i j : Fin n) : f i = f j := by
  have toFirst (t : ℕ) (ht : t < n) : f ⟨0,by omega⟩ = f ⟨t,ht⟩ := by
    induction t with
    | zero => rfl
    | succ t ih => exact (ih (by omega)).trans (ha ⟨t,by omega⟩ ⟨t+1,ht⟩ rfl)
  exact (toFirst i.val i.isLt).symm.trans (toFirst j.val j.isLt)

end E142Rigidity

namespace E142Rigidity

open E142Period

/-- A complete window of `d` holes uses every residue exactly once. -/
theorem profile_window_bijective {m h k d t : ℕ} (P : Fin (m-1) → Fin h)
    (hhk : h ≤ k) (hk : 0 < k) (hd : 0 < d) (ht : t+d ≤ m-1)
    (H : ProfileHits m h k P) :
    Function.Bijective (windowResidues (holePoint k P) d t hd ht) := by
  suffices hsurj : Function.Surjective (windowResidues (holePoint k P) d t hd ht) from
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  intro a
  obtain ⟨i,hi,hi',ha⟩ := profile_window_residue P hhk hk hd ht H a
  let u : Fin d := ⟨i.val-t,by omega⟩
  have hu : indexInWindow t ht u = i := Fin.ext (by change t+(i.val-t)=i.val; omega)
  refine ⟨u,Fin.ext ?_⟩
  change holePoint k P (indexInWindow t ht u) % d = a.val
  rwa [hu]

theorem hole_modEq_step {m h k d : ℕ} (P : Fin (m-1) → Fin h) (hhk : h ≤ k)
    (hk : 0 < k) (hd : 0 < d) (H : ProfileHits m h k P) {i j : Fin (m-1)}
    (hij : j.val = i.val+d) : holePoint k P i ≡ holePoint k P j [MOD d] :=
  window_slide _ hd (fun _ ht => (profile_window_bijective P hhk hk hd ht H).2) i j hij

theorem profile_modEq_step {m h k d : ℕ} (P : Fin (m-1) → Fin h) (hhk : h ≤ k)
    (hk : 0 < k) (hd : 0 < d) (H : ProfileHits m h k P) {i j : Fin (m-1)}
    (hij : j.val = i.val+d) : (P i).val ≡ (P j).val [MOD d] :=
  profile_residue_of_hole_residue P hhk hij (hole_modEq_step P hhk hk hd H hij)

theorem hole_parity_adjacent {m h k : ℕ} (P : Fin (m-1) → Fin h) (hhk : h ≤ k)
    (hk : 0 < k) (H : ProfileHits m h k P) {i j : Fin (m-1)} (hij : j.val = i.val+1) :
    holePoint k P i % 2 ≠ holePoint k P j % 2 :=
  window_adjacent_two _ (fun _ ht => (profile_window_bijective P hhk hk (by decide) ht H).2) i j hij

theorem profile_same_parity_of_odd {m h k : ℕ} (P : Fin (m-1) → Fin h)
    (hhk : h ≤ k) (hk : 0 < k) (H : ProfileHits m h k P) (ho : k % 2 = 1) :
    ∀ i j, (P i).val % 2 = (P j).val % 2 :=
  fin_eq_of_adjacent_eq _ (fun _ _ hij =>
    (profile_parity_adjacent P hhk hij (hole_parity_adjacent P hhk hk H hij)).mpr ho)

theorem profile_adjacent_delta_odd_of_even {m h k : ℕ} (P : Fin (m-1) → Fin h)
    (hhk : h ≤ k) (hk : 0 < k) (H : ProfileHits m h k P) (he : k % 2 = 0)
    (hmon : Monotone P) (i j : Fin (m-1)) (hij : j.val = i.val+1) :
    ((P j).val-(P i).val)%2=1 := by
  have hp := profile_parity_adjacent P hhk hij (hole_parity_adjacent P hhk hk H hij)
  have hle : (P i).val ≤ (P j).val := hmon (show i ≤ j by change i.val ≤ j.val; omega)
  omega

end E142Rigidity

namespace E142Period

theorem profileHits_monotone {m h k : ℕ} (hm : 2 ≤ m) (hhm : h ≤ m) (hmk : m ≤ k)
    {P : Fin (m-1) → Fin h} (hhits : ProfileHits m h k P) : Monotone P := by
  obtain _ | _ | m := m <;> try omega
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  by_contra! hfail
  let a := i.castSucc
  let b := i.succ
  have horder := holePoint_strictMono (hhm.trans hmk) P
  have hgap : holePoint k P a + k < holePoint k P b := by
    change (P i.succ).val < (P i.castSucc).val at hfail
    have hab := (P i.castSucc).isLt
    dsimp [holePoint,a,b]
    simp only [Nat.add_one_mul]
    omega
  have hend := (Finset.mem_Icc.mp (holePoint_mem (hhm.trans hmk) P b)).2
  obtain ⟨l,j,hj,he⟩ := hhits (holePoint k P a+1) 1 (by omega) (by omega) (by omega)
  by_cases hl : l ≤ a
  · have hle := horder.monotone hl
    omega
  · have hlb : b ≤ l := by
      change i.val+1 ≤ l.val
      change ¬ l.val ≤ i.val at hl
      omega
    have hle := horder.monotone hlb
    omega

end E142Period

namespace E142Rigidity
open E142Period

theorem odd_shape_five {m h k : ℕ} (hm : 5 ≤ m) (hhm : h ≤ m) (hmk : m ≤ k)
    (P : Fin (m-1) → Fin h) (H : ProfileHits m h k P) (hk : k%2 = 1) :
    ∀ i j, P i = P j := by
  have hmon := profileHits_monotone (by omega : 2 ≤ m) hhm hmk H
  exact of_step_residues hm hhm P hmon
    (profile_same_parity_of_odd P (hhm.trans hmk) (by omega) H hk)
    (fun _ _ _ hd hij => profile_modEq_step P (hhm.trans hmk) (by omega) hd H hij)

private lemma affine_four {h : ℕ} (hh : h ≤ 4) (P : Fin (4-1) → Fin h) (hmon : Monotone P)
    (hodd : ∀ i j : Fin (4-1), j.val = i.val+1 → ((P j).val-(P i).val)%2 = 1) :
    ∀ i, (P i).val = (P 0).val + i.val := by
  have h₁ := hodd 0 1 rfl
  have h₂ := hodd 1 2 rfl
  have ht := (P 2).isLt
  have h₀₁ : (P 0).val ≤ (P 1).val := hmon (by decide : (0 : Fin 3) ≤ 1)
  have h₁₂ : (P 1).val ≤ (P 2).val := hmon (by decide : (1 : Fin 3) ≤ 2)
  have one : (P 1).val = (P 0).val + 1 := by omega
  have two : (P 2).val = (P 0).val + 2 := by omega
  intro i
  fin_cases i
  · rfl
  · exact one
  · exact two

theorem even_shape {m h k : ℕ} (hm : 4 ≤ m) (hhm : h ≤ m) (hmk : m ≤ k)
    (P : Fin (m-1) → Fin h) (H : ProfileHits m h k P) (hk : k%2 = 0) :
    ∀ i, (P i).val = (P ⟨0, by omega⟩).val + i.val := by
  have hmon := profileHits_monotone (by omega : 2 ≤ m) hhm hmk H
  have hodd := profile_adjacent_delta_odd_of_even P (hhm.trans hmk) (by omega) H hk hmon
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact affine_four hhm P hmon hodd
  · exact of_adjacent_odd (by omega) hhm P hmon hodd

end E142Rigidity

namespace E142Period

private theorem same_offsets {a b c : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (hab : a ≤ b) (hbc : b ≤ c) (eab : a%2 = b%2) (ebc : b%2 = c%2)
    (sum : (a+b+c)%3=0) : b=a ∧ c=a := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *

private theorem parity_transfer {x y a b : ℕ} (hxy : x%2 ≠ y%2)
    (ha : (x%2+a%2)%2=1) (hb : (y%2+b%2)%2=0) : a%2=b%2 := by omega

private theorem distinct_three_sum {x y z : ℕ}
    (hd : x%3 ≠ y%3 ∧ y%3 ≠ z%3 ∧ x%3 ≠ z%3) : (x+y+z)%3=0 := by
  have sr : x%3+y%3+z%3=3 := by omega
  rw [Nat.add_mod (x+y) z, Nat.add_mod x y]
  omega

set_option maxHeartbeats 600000 in
/-- For four blocks, odd length forces the three deficits to coincide. -/
theorem four_odd_constant {h k : ℕ} (hh : h ≤ 4) (hk : 4 ≤ k) (hodd : k % 2 = 1)
    (P : Fin (4-1) → Fin h) (hP : ProfileHits 4 h k P) : ∀ i, P i = P 0 := by
  let a := (P 0).val
  let b := (P 1).val
  let c := (P 2).val
  have hm := profileHits_monotone (m := 4) (by decide) hh hk hP
  have hab : a ≤ b := hm (show (0 : Fin 3) ≤ 1 by decide)
  have hbc : b ≤ c := hm (show (1 : Fin 3) ≤ 2 by decide)
  have hc : c < 4 := lt_of_lt_of_le (P 2).isLt hh
  let x := k-a
  let y := 2*k-b
  let z := 3*k-c
  have px : x+a=k := by dsimp [x]; omega
  have py : y+b=2*k := by dsimp [y]; omega
  have pz : z+c=3*k := by dsimp [z]; omega
  have cover (s d : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) (he : s+(k-1)*d ≤ 4*k-h) :
      ∃ j < k, s+j*d=x ∨ s+j*d=y ∨ s+j*d=z := by
    obtain ⟨i,j,hj,hij⟩ := hP s d hs hd he
    refine ⟨j,hj,?_⟩
    fin_cases i
    · left; simpa [holePoint, x, a] using hij
    · right; left; simpa [holePoint, y, b] using hij
    · right; right; simpa [holePoint, z, c] using hij
  have first (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 2) : s%2=x%2 ∨ s%2=y%2 := by
    obtain ⟨j,hj,he⟩ := cover s 2 hs (by decide) (by omega)
    omega
  have last (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 2) : (k+s)%2=y%2 ∨ (k+s)%2=z%2 := by
    obtain ⟨j,hj,he⟩ := cover (k+s) 2 (by omega) (by decide) (by omega)
    omega
  have three (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 3) : s%3=x%3 ∨ s%3=y%3 ∨ s%3=z%3 := by
    obtain ⟨j,hj,he⟩ := cover s 3 hs (by decide) (by omega)
    omega
  have two₁ : x%2 ≠ y%2 := by
    have := first 1 (by decide) (by decide)
    have := first 2 (by decide) (by decide)
    omega
  have two₂ : y%2 ≠ z%2 := by
    have := last 1 (by decide) (by decide)
    have := last 2 (by decide) (by decide)
    omega
  have distinct : x%3 ≠ y%3 ∧ y%3 ≠ z%3 ∧ x%3 ≠ z%3 := by
    have := three 1 (by decide) (by decide)
    have := three 2 (by decide) (by decide)
    have := three 3 (by decide) (by decide)
    omega
  have m₂a : (x%2 + a%2)%2 = 1 := by rw [← Nat.add_mod, px, hodd]
  have m₂b : (y%2 + b%2)%2 = 0 := by rw [← Nat.add_mod, py]; simp
  have m₂c : (z%2 + c%2)%2 = 1 := by rw [← Nat.add_mod, pz, Nat.mul_mod, hodd]
  have eab := parity_transfer two₁ m₂a m₂b
  have ebc := (parity_transfer two₂.symm m₂c m₂b).symm
  have hs := distinct_three_sum distinct
  have tot : (a+b+c)+(x+y+z)=6*k := by omega
  have os : (a+b+c)%3=0 := by
    have q := congrArg (fun t : ℕ => t%3) tot
    change ((a+b+c)+(x+y+z))%3=(6*k)%3 at q
    rw [Nat.add_mod, hs, Nat.add_zero, Nat.mod_mod, Nat.mul_mod] at q
    simpa using q
  have delta := same_offsets (by omega : a < 4) (by omega : b < 4) hc hab hbc eab ebc os
  intro i
  apply Fin.ext
  fin_cases i
  · rfl
  · exact delta.1
  · exact delta.2

end E142Period

namespace E142Rigidity
open E142Period

theorem odd_shape {m h k : ℕ} (hm : 4 ≤ m) (hhm : h ≤ m) (hmk : m ≤ k)
    (P : Fin (m-1) → Fin h) (H : ProfileHits m h k P) (hk : k%2 = 1) :
    ∀ i j, P i = P j := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · intro i j
    have heq := four_odd_constant hhm hmk hk P H
    exact (heq i).trans (heq j).symm
  · exact odd_shape_five (by omega) hhm hmk P H hk

end E142Rigidity

namespace E142Period

theorem sorted_holes_band {m h k : ℕ} (D : Finset ℕ) (hc : D.card = m-1)
    (hm : 2 ≤ m) (hh : 1 ≤ h) (hhm : h ≤ m) (hmk : m ≤ k)
    (hit : ∀ s : ℕ, 0 < s → s+k-1 ≤ m*k-h → ∃ x ∈ D, s ≤ x ∧ x < s+k)
    (i : Fin (m-1)) :
    (i.val+1)*k-(h-1) ≤ D.orderEmbOfFin hc i ∧ D.orderEmbOfFin hc i ≤ (i.val+1)*k := by
  classical
  have blocks (q : ℕ) (hq : q ≤ k-h) (j : Fin (m-1)) :
      q+j.val*k+1 ≤ D.orderEmbOfFin hc j ∧ D.orderEmbOfFin hc j < q+j.val*k+1+k := by
    have pick (t : Fin (m-1)) :
        ∃ x ∈ D, q+t.val*k+1 ≤ x ∧ x < q+t.val*k+1+k := by
      apply hit (q+t.val*k+1) (by omega)
      have ht : t.val+2 ≤ m := by omega
      have hb := Nat.mul_le_mul_right k ht
      simp only [Nat.add_mul, Nat.two_mul] at hb
      omega
    choose f hf hlo hhi using pick
    have hmono : StrictMono f := by
      intro u v huv
      have hle := Nat.mul_le_mul_right k (show u.val+1 ≤ v.val from huv)
      simp only [Nat.add_mul, Nat.one_mul] at hle
      have hu := hhi u
      have hv := hlo v
      omega
    have hEq := Finset.orderEmbOfFin_unique hc hf hmono
    simpa only [← hEq] using And.intro (hlo j) (hhi j)
  have hleft := (blocks 0 (by omega) i).2
  have hright := (blocks (k-h) le_rfl i).1
  simp only [Nat.add_mul, Nat.one_mul, Nat.zero_add] at *
  omega

end E142Period


namespace E142Period

lemma holePoint_separated {m h k : ℕ} (hk : h ≤ k) (P Q : Fin (m-1) → Fin h)
    {i j : Fin (m-1)} (hij : i < j) : holePoint k P i < holePoint k Q j := by
  have hle : (i.val+1)*k ≤ j.val*k := Nat.mul_le_mul_right k hij
  have hq := (Q j).isLt
  unfold holePoint
  rw [Nat.succ_mul j.val k]
  omega

lemma holePoint_index_eq {m h k : ℕ} (hk : h ≤ k) {P Q : Fin (m-1) → Fin h}
    {i j : Fin (m-1)} (he : holePoint k P i = holePoint k Q j) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · exact (holePoint_separated hk P Q hij).ne he
  · exact (holePoint_separated hk Q P hji).ne he.symm

theorem holeSet_card {m h k : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h) :
    (holeSet k P).card = m-1 := by
  have inj : Function.Injective (holePoint k P) := fun _ _ he => holePoint_index_eq hk he
  simp [holeSet, Finset.card_image_of_injective _ inj]

theorem holeSet_subset {m h k : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h) :
    holeSet k P ⊆ Finset.Icc 1 (m*k-h) := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  have hi := i.isLt
  have hp := (P i).isLt
  have hle := Nat.mul_le_mul_right k (show i.val+1+1 ≤ m by omega)
  rw [Nat.succ_mul, Nat.succ_mul] at hle
  apply Finset.mem_Icc.mpr
  unfold holePoint
  rw [Nat.succ_mul]
  omega

theorem holeSet_injective {m h k : ℕ} (hk : h ≤ k) :
    Function.Injective (holeSet (m := m) (h := h) k) := by
  intro P Q he
  funext i
  have hmem : holePoint k P i ∈ holeSet k Q := he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨j, -, hji⟩ := Finset.mem_image.mp hmem
  have hij := holePoint_index_eq hk hji
  subst j
  apply Fin.ext
  change (i.val+1)*k-(Q i).val = (i.val+1)*k-(P i).val at hji
  rw [Nat.succ_mul] at hji
  have hp := (P i).isLt
  have hq := (Q i).isLt
  omega


/-- A progression-free set misses a point in every block of `k` consecutive integers. -/
private theorem missedConsecutive {s : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hs : (s : Set ℕ).IsAPOfLengthFree k) (a : ℕ) :
    ∃ x, a ≤ x ∧ x < a + k ∧ x ∉ s := by
  by_contra! h
  let block := Finset.Ico a (a+k)
  have hsub : (block : Set ℕ) ⊆ s := by
    intro x hx
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hx
    exact h x hl hr
  have hap : (block : Set ℕ).IsAPOfLength k := by
    refine ⟨a, 1, ?_, ?_⟩
    · simp [block]
    · ext x
      simp only [block, Finset.mem_coe, Finset.mem_Ico, Set.mem_ofPred_eq,
        nsmul_eq_mul, Nat.cast_id, mul_one, ENat.natCast_lt_natCast]
      constructor
      · rintro ⟨hl, hr⟩
        exact ⟨x-a, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
  have hl : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  exact hl.not_ge (hs block hsub hap)



/-- Every near-full progression-free set has a unique profile of missing points. -/
theorem profile_unique {m h k : ℕ} {S : Finset ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmk : m ≤ k) (hS : S ⊆ Finset.Icc 1 (m*k-h))
    (hcard : S.card = m*k-h-(m-1)) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ∃! P : Fin (m-1) → Fin h, Finset.Icc 1 (m*k-h) \ S = holeSet k P := by
  classical
  let D := Finset.Icc 1 (m*k-h) \ S
  have hroom : m-1 ≤ m*k-h := by
    have := Nat.mul_le_mul_left m (show 2 ≤ k by omega)
    omega
  have hc : D.card = m-1 := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset hS, Nat.card_Icc, hcard]
    omega
  have hit (s : ℕ) (hs : 0 < s) (hend : s+k-1 ≤ m*k-h) :
      ∃ x ∈ D, s ≤ x ∧ x < s+k := by
    obtain ⟨x, lo, up, miss⟩ := missedConsecutive (by omega : 1 < k) hfree s
    exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), miss⟩, lo, up⟩
  have band := sorted_holes_band D hc hm hh hhm hmk hit
  let P (i : Fin (m-1)) : Fin h := ⟨(i.val+1)*k - D.orderEmbOfFin hc i, by
    have := band i
    omega⟩
  have recovers : holePoint k P = ⇑(D.orderEmbOfFin hc) := by
    funext i
    have := (band i).2
    dsimp [holePoint, P]
    omega
  have heq : D = holeSet k P := by rw [holeSet, recovers, Finset.image_orderEmbOfFin_univ]
  refine ⟨P, heq, ?_⟩
  intro Q hQ
  exact holeSet_injective (hhm.trans hmk) (hQ.symm.trans heq)


end E142Period

namespace E142Period

/-- Each designated band contains one hole, with no contribution from adjacent bands. -/
theorem holeSet_unique_band {m h k : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h) (i : Fin (m-1)) :
    ∃! x : ℕ, x ∈ holeSet k P ∧ (i.val+1)*k-(h-1) ≤ x ∧ x ≤ (i.val+1)*k := by
  refine ⟨holePoint k P i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩, ?_⟩
  · have := (P i).isLt
    unfold holePoint
    omega
  · exact Nat.sub_le _ _
  · rintro x ⟨hx, hlo, hhi⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    by_cases hji : j = i
    · rw [hji]
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have hle := Nat.mul_le_mul_right k (show j.val+1 ≤ i.val from hlt)
      rw [Nat.succ_mul i.val k] at hlo
      unfold holePoint at hlo
      omega
    · have hle := Nat.mul_le_mul_right k (show i.val+1 ≤ j.val from hgt)
      have := (P j).isLt
      unfold holePoint at hhi
      rw [Nat.succ_mul j.val k] at hhi
      omega

/-- In any extremal-size progression-free set there is exactly one missing
point in each of the bands of width h. -/
theorem missing_point_unique_band {m h k : ℕ} {S : Finset ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmk : m ≤ k) (hS : S ⊆ Finset.Icc 1 (m*k-h))
    (hcard : S.card = m*k-h-(m-1)) (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (i : Fin (m-1)) : ∃! x : ℕ, x ∈ Finset.Icc 1 (m*k-h) \ S ∧
      (i.val+1)*k-(h-1) ≤ x ∧ x ≤ (i.val+1)*k := by
  obtain ⟨P, hp, -⟩ := profile_unique hm hh hhm hmk hS hcard hfree
  rw [hp]
  exact holeSet_unique_band (hhm.trans hmk) P i

end E142Period

namespace E142Period

/-- Removing `H` kills every length-`k` progression exactly when each positive-step
progression contained in the interval has a term in `H`. -/
theorem free_sdiff_iff_hits {k N : ℕ} (hk : 2 ≤ k) (H : Finset ℕ) :
    (((Finset.Icc 1 N \ H : Finset ℕ) : Set ℕ)).IsAPOfLengthFree k ↔
      ∀ s d : ℕ, 1 ≤ s → 1 ≤ d → s + (k-1)*d ≤ N → ∃ i < k, s+i*d ∈ H := by
  constructor
  · intro hf s d hs hd he
    by_contra h
    let P := (Finset.range k).image (fun i => s+i*d)
    have hinj : Function.Injective (fun i : ℕ => s+i*d) := by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hAP : (P : Set ℕ).IsAPOfLength k := by
      refine ⟨s, d, ?_, ?_⟩
      · simp [P, Finset.card_image_of_injective _ hinj]
      · ext x
        simp [P]
    have hsub : (P : Set ℕ) ⊆ (↑(Finset.Icc 1 N \ H) : Set ℕ) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (show x ∈ P from hx)
      have hik := Finset.mem_range.mp hi
      have := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), fun hh => h ⟨i, hik, hh⟩⟩
    have hlt : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 1 < k by omega)
    exact hlt.not_ge (hf P hsub hAP)
  · intro hits T hsub hAP
    obtain ⟨s, d, hc, ht⟩ := hAP
    have hmem (i : ℕ) (hi : i < k) : s+i*d ∈ T := by
      rw [ht]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    by_cases hd : d = 0
    · have hs : T = {s} := by
        apply Set.Subset.antisymm
        · rw [ht, hd]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      simpa [hs] using hc.ge
    · have hm (i : ℕ) (hi : i < k) := Finset.mem_sdiff.mp (hsub (hmem i hi))
      have hbnd (i : ℕ) (hi : i < k) := Finset.mem_Icc.mp (hm i hi).1
      obtain ⟨i, hi, hh⟩ := hits s d (by simpa using (hbnd 0 (by omega)).1)
        (by omega) (hbnd (k-1) (by omega)).2
      exact ((hm i hi).2 hh).elim

theorem profileSet_card {m h k : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h) :
    (profileSet k P).card = m*k-h-(m-1) := by
  rw [profileSet, Finset.card_sdiff_of_subset (holeSet_subset hk P), Nat.card_Icc,
    holeSet_card hk]
  omega

theorem profileSet_injective {m h k : ℕ} (hk : h ≤ k) :
    Function.Injective (profileSet (m := m) (h := h) k) := by
  intro P Q he
  apply holeSet_injective hk
  have h := congrArg (fun S => Finset.Icc 1 (m*k-h) \ S) he
  simpa only [profileSet, Finset.sdiff_sdiff_eq_self (holeSet_subset hk P),
    Finset.sdiff_sdiff_eq_self (holeSet_subset hk Q)] using h

theorem profileSet_free_iff_hits {m h k : ℕ} (hk : 2 ≤ k) (P : Fin (m-1) → Fin h) :
    ((profileSet k P : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ↔ ProfileHits m h k P := by
  rw [profileSet, free_sdiff_iff_hits hk]
  constructor
  · intro H s d hs hd he
    obtain ⟨j,hj,hm⟩ := H s d hs hd he
    obtain ⟨i, -,hi⟩ := Finset.mem_image.mp hm
    exact ⟨i,j,hj,hi.symm⟩
  · intro H s d hs hd he
    obtain ⟨i,j,hj,hi⟩ := H s d hs hd he
    exact ⟨j,hj,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩⟩

theorem validSets_eq_image {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h) (hhm : h ≤ m) (hmk : m ≤ k) :
    validSets m h k = (validProfiles m h k).image (profileSet k) := by
  classical
  ext S
  simp only [validSets, validProfiles, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powersetCard, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hsub,hcard⟩,hf⟩
    obtain ⟨P,hP,-⟩ := profile_unique hm hh hhm hmk hsub hcard hf
    have hrec : profileSet k P = S := by
      rw [profileSet, ← hP, Finset.sdiff_sdiff_eq_self hsub]
    exact ⟨P,(profileSet_free_iff_hits (hm.trans hmk) P).mp (hrec ▸ hf),hrec⟩
  · rintro ⟨P,hP,rfl⟩
    exact ⟨⟨Finset.sdiff_subset, profileSet_card (hhm.trans hmk) P⟩,
      (profileSet_free_iff_hits (hm.trans hmk) P).mpr hP⟩

theorem validSets_card_eq_validProfiles {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmk : m ≤ k) : (validSets m h k).card = (validProfiles m h k).card := by
  rw [validSets_eq_image hm hh hhm hmk, Finset.card_image_of_injective _
    (profileSet_injective (hhm.trans hmk))]

end E142Period

namespace E142Rigidity

open E142Period
open scoped Classical

/-- The small-step test in the count formula. -/
def smallStepsCoprime (u m : ℕ) : Prop := ∀ d : ℕ, 1 ≤ d → d < m → Nat.Coprime u d

/-- Closed formula for the ordinary (unlabelled) subsets of the given size. -/
noncomputable def holeCount (m h k : ℕ) : ℕ :=
  if k%2 = 1 then
    if smallStepsCoprime k m ∧ (h = m ∨ Nat.Coprime k m) then h else 0
  else if smallStepsCoprime (k-1) m then
    if h = m then 2 else if h+1 = m ∧ ¬Nat.Coprime (k-1) m then 1 else 0
  else 0

/-- Every admissible value in the fixed-deficit interval is counted by `holeCount`. -/
theorem validSets_card_closed {m h k : ℕ} (hm : 4 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmk : m ≤ k) : (validSets m h k).card = holeCount m h k := by
  rw [validSets_card_eq_validProfiles (by omega) hh hhm hmk]
  by_cases hodd : k%2 = 1
  · simp only [holeCount, if_pos hodd]
    apply count_constant_profiles hm
    · intro P hp
      let i₀ : Fin (m-1) := ⟨0,by omega⟩
      exact ⟨P i₀,funext (fun i => odd_shape hm hhm hmk P hp hodd i i₀)⟩
    · exact constant_profile_iff (by omega) hh hhm hmk
  · simp only [holeCount, if_neg hodd, smallStepsCoprime]
    apply increasing_profiles_count (by omega) hhm
    · intro P hp
      exact ⟨(P ⟨0,by omega⟩).val,even_shape hm hhm hmk P hp (by omega)⟩
    · exact rising_hits_iff (by omega) hhm hmk

end E142Rigidity

/-
# The count for all numbers of blocks

The ordinary subset count is `holeCount m h k`, with one additional subset
exactly when `m=h=3` and `k` is odd. In that case the extra pair of
deficits is `(0,2)`, beside the three constant profiles.
-/

namespace E142Rigidity

open E142Period

/-- Each residue must occur in every complete index window. At step `m` there are only
    `m-1` holes, and the admissible lanes are the first `m-h` positive residues. -/
theorem profileHits_of_windows {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmk : m ≤ k) (P : Fin (m-1) → Fin h) (hP : Monotone P)
    (windows : ∀ d t : ℕ, 0 < d → t+d ≤ m-1 → ∀ a : Fin d,
      ∃ i : Fin (m-1), t ≤ i.val ∧ i.val < t+d ∧ holePoint k P i % d = a.val)
    (lastStep : ∀ r : ℕ, 1 ≤ r → r ≤ m-h →
      ∃ i : Fin (m-1), holePoint k P i % m = r % m) : ProfileHits m h k P := by
  have hk := hhm.trans hmk
  apply (profileHits_iff_lanes hm hh hhm hmk P).mpr
  intro d r hd hdm hr hrd hactive
  apply (laneHits_iff_gaps _ (by omega) hr hrd).mpr
  right
  have pick (t : ℕ) (ht : t ≤ m-1-d) : ∃ i : Fin (m-1),
      t ≤ i.val ∧ i.val < t+d ∧ holePoint k P i % d = r % d := by
    rcases lt_or_eq_of_le hdm with hlt | rfl
    · exact windows d t hd (by omega) ⟨r%d, Nat.mod_lt r hd⟩
    · obtain ⟨i,hi⟩ := lastStep r hr (by omega)
      have := i.isLt
      exact ⟨i, by omega, by omega, hi⟩
  have inLane (i : Fin (m-1)) (hi : holePoint k P i % d = r % d) :
      holePoint k P i ∈ laneHoles (m*k-h) d r (holeSet k P) := by
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp (holePoint_mem hk P i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, lo, up, hi⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i,_,hi,hres⟩ := pick 0 (Nat.zero_le _)
    exact ⟨_, inLane i hres, (first_gap_iff hk P i d).mpr (by omega)⟩
  · obtain ⟨i,hi,_,hres⟩ := pick (m-1-d) le_rfl
    exact ⟨_, inLane i hres, (last_gap_iff hk P i d).mpr (by omega)⟩
  · intro x hx y hy hxy hconsec
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
    have hmono := holePoint_strictMono hk P
    apply (inner_gap_iff hk P hP (hmono.lt_iff_lt.mp hxy).le d).mpr
    by_contra! hgap
    have := j.isLt
    obtain ⟨z,hiz,hzj,hz⟩ := pick (i.val+1) (by omega)
    apply hconsec _ (inLane z hz)
    · apply hmono
      change i.val < z.val
      omega
    · apply hmono
      change z.val < j.val
      omega

end E142Rigidity

namespace E142Rigidity

open E142Period

/-- For three blocks, the only extra odd-length profile is the pair of deficits
`(0,2)`, corresponding to deleted points `k` and `2*k-2`. -/
theorem three_blocks_full_odd_iff {k : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1)
    (P : Fin 2 → Fin 3) : ProfileHits 3 3 k P ↔
      P 0 = P 1 ∨ (P 0 = 0 ∧ P 1 = 2) := by
  constructor
  · intro H
    have hp := profile_same_parity_of_odd (m := 3) P hk (by omega) H ho 0 1
    have hle : (P 0).val ≤ (P 1).val :=
      (profileHits_monotone (by decide) (by decide) hk H) (by decide : (0 : Fin 2) ≤ 1)
    have h0 := (P 0).isLt
    have h1 := (P 1).isLt
    by_cases he : P 0 = P 1
    · exact Or.inl he
    · have hne : (P 0).val ≠ (P 1).val := fun h => he (Fin.ext h)
      exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · intro h
    have hle : P 0 ≤ P 1 := by rcases h with he | ⟨h0,h1⟩ <;> simp [*]
    have hmon : Monotone P := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hle | exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
    apply profileHits_of_windows (by decide) (by decide) (by decide) hk P hmon
    · intro d t hd ht a
      change t+d ≤ 2 at ht
      have hbound : d ≤ 2 := by omega
      interval_cases d
      · exact ⟨⟨t, by omega⟩, le_rfl, Nat.lt_succ_self t, by have := a.isLt; simp; omega⟩
      · have ht0 : t = 0 := by omega
        subst t
        have hpar : holePoint (m := 3) k P 0 % 2 ≠ holePoint (m := 3) k P 1 % 2 := by
          change (1*k-(P 0).val)%2 ≠ (2*k-(P 1).val)%2
          rw [Nat.one_mul]
          have h0 := (P 0).isLt
          have h1 := (P 1).isLt
          rcases h with he | ⟨he0,he1⟩
          · rw [he]; omega
          · rw [he0,he1]; change (k-0)%2 ≠ (2*k-2)%2; omega
        by_cases he : holePoint (m := 3) k P 0 % 2 = a.val
        · exact ⟨0, by decide, by decide, he⟩
        · exact ⟨1, by decide, by decide, by have := a.isLt; omega⟩
    · intro r hr htop
      omega

theorem three_blocks_full_odd_card {k : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1) :
    (validProfiles 3 3 k).card = 4 := by
  have he : validProfiles 3 3 k = Finset.univ.filter
      (fun P : Fin 2 → Fin 3 => P 0 = P 1 ∨ (P 0 = 0 ∧ P 1 = 2)) := by
    ext P
    simp only [validProfiles, Finset.mem_filter, Finset.mem_univ, true_and]
    exact three_blocks_full_odd_iff hk ho P
  rw [he]
  decide

theorem three_blocks_full_odd_sets_card {k : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1) :
    (validSets 3 3 k).card = 4 :=
  (validSets_card_eq_validProfiles (by decide) (by decide) (by decide) hk).trans
    (three_blocks_full_odd_card hk ho)

/-- Below the exceptional endpoint, parity forces the two deficits to agree. -/
theorem three_blocks_short_odd_iff {k h : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1)
    (hh : 1 ≤ h) (hs : h < 3) (P : Fin 2 → Fin h) :
    ProfileHits 3 h k P ↔ P 0 = P 1 ∧ Nat.Coprime k 3 := by
  have hconst (c : Fin h) : ProfileHits 3 h k (fun _ => c) ↔ Nat.Coprime k 3 := by
    rw [constant_profile_iff (by decide) hh hs.le hk]
    have cop (d : ℕ) (hd : 1 ≤ d) (hd3 : d < 3) : Nat.Coprime k d := by
      interval_cases d
      · simp
      · exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
    exact (and_iff_right cop).trans (or_iff_right hs.ne)
  have const_of_eq (he : P 0 = P 1) : P = fun _ => P 0 := by
    funext i
    fin_cases i
    · rfl
    · exact he.symm
  constructor
  · intro H
    have par := profile_same_parity_of_odd (m := 3) P (by omega) (by omega) H ho 0 1
    have he : P 0 = P 1 := Fin.ext (by have := (P 0).isLt; have := (P 1).isLt; omega)
    exact ⟨he, (hconst _).mp (const_of_eq he ▸ H)⟩
  · rintro ⟨he, hc⟩
    rw [const_of_eq he]
    exact (hconst _).mpr hc

theorem three_blocks_short_odd_sets_card {k h : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1)
    (hh : 1 ≤ h) (hs : h < 3) :
    (validSets 3 h k).card = if Nat.Coprime k 3 then h else 0 := by
  rw [validSets_card_eq_validProfiles (by decide) hh hs.le hk]
  by_cases hc : Nat.Coprime k 3
  · have he : validProfiles 3 h k =
        Finset.univ.filter (fun P : Fin 2 → Fin h => P 0 = P 1) := by
      ext P
      simp only [validProfiles, Finset.mem_filter, Finset.mem_univ, true_and,
        three_blocks_short_odd_iff hk ho hh hs]
      exact and_iff_left hc
    rw [he, if_pos hc]
    interval_cases h <;> decide
  · have he : validProfiles 3 h k = ∅ := by
      classical
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro P hp
      exact hc (((three_blocks_short_odd_iff hk ho hh hs P).mp (Finset.mem_filter.mp hp).2).2)
    rw [he, if_neg hc, Finset.card_empty]

/-- Exact count for three blocks and all permitted endpoint offsets. -/
theorem three_blocks_odd_sets_card {k h : ℕ} (hk : 3 ≤ k) (ho : k % 2 = 1)
    (hh : 1 ≤ h) (hh3 : h ≤ 3) : (validSets 3 h k).card =
      if h = 3 then 4 else if Nat.Coprime k 3 then h else 0 := by
  by_cases he : h = 3
  · subst h
    rw [if_pos rfl]
    exact three_blocks_full_odd_sets_card hk ho
  · rw [if_neg he]
    exact three_blocks_short_odd_sets_card hk ho hh (by omega)

/-- With two blocks the sole deleted point has `h` possible positions. -/
theorem two_blocks_profile_iff {k h : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h) (hh2 : h ≤ 2)
    (P : Fin 1 → Fin h) : ProfileHits 2 h k P ↔ h = 2 ∨ Nat.Coprime k 2 := by
  have he : P = fun _ => P 0 := funext (fun i => congrArg P (Subsingleton.elim i 0))
  rw [he, constant_profile_iff (by decide) hh hh2 hk]
  refine and_iff_right ?_
  intro d hd hd2
  have heq : d = 1 := by omega
  simp [heq]

theorem two_blocks_sets_card {k h : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h) (hh2 : h ≤ 2) :
    (validSets 2 h k).card = if h = 2 ∨ Nat.Coprime k 2 then h else 0 := by
  rw [validSets_card_eq_validProfiles (by decide) hh hh2 hk]
  by_cases good : h = 2 ∨ Nat.Coprime k 2
  · have he : validProfiles 2 h k = Finset.univ := by
      classical
      apply Finset.eq_univ_of_forall
      intro P
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (two_blocks_profile_iff hk hh hh2 P).mpr good⟩
    rw [he, if_pos good]
    simp
  · have he : validProfiles 2 h k = ∅ := by
      classical
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro P hp
      exact good ((two_blocks_profile_iff hk hh hh2 P).mp (Finset.mem_filter.mp hp).2)
    rw [he, if_neg good, Finset.card_empty]

/-- For even length the three-block case follows the same slope-one formula
as the cases with more blocks. -/
theorem three_blocks_even_sets_card {h k : ℕ} (hh : 1 ≤ h) (hh3 : h ≤ 3)
    (hk : 3 ≤ k) (he : k%2 = 0) : (validSets 3 h k).card =
      if h = 3 then 2 else if h+1 = 3 ∧ ¬Nat.Coprime (k-1) 3 then 1 else 0 := by
  classical
  have small : ∀ d : ℕ, 0 < d → d < 3 → Nat.Coprime (k-1) d := by
    intro d hd hd3
    interval_cases d
    · simp
    · exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  rw [validSets_card_eq_validProfiles (by decide) hh hh3 hk]
  refine (increasing_profiles_count (m := 3) (k := k) (by decide) hh3 ?_ ?_).trans (if_pos small)
  · intro P H
    have mono := profileHits_monotone (by decide) hh3 hk H
    have delta := profile_adjacent_delta_odd_of_even (m := 3) P (by omega)
      (by omega) H he mono (0 : Fin 2) 1 (by decide)
    refine ⟨(P 0).val, ?_⟩
    intro i
    change Fin 2 at i
    fin_cases i
    · rfl
    · have h0 := (P 0).isLt
      have h1 := (P 1).isLt
      change (P 1).val = (P 0).val+1
      omega
  · exact rising_hits_iff (by decide) hh3 hk

end E142Rigidity

namespace E142Rigidity

open E142Period
open scoped Classical

private theorem small_test_two (u : ℕ) : smallStepsCoprime u 2 := by
  intro d hd hdm
  obtain rfl : d = 1 := by omega
  simp

private theorem small_test_three {u : ℕ} (hu : u%2=1) : smallStepsCoprime u 3 := by
  intro d hd hdm
  rcases (by omega : d=1 ∨ d=2) with rfl | rfl
  · simp
  · exact Nat.coprime_two_right.mpr ⟨u/2, by omega⟩

private theorem count_two {h k : ℕ} (hh : 1 ≤ h) (hhm : h ≤ 2) (hmk : 2 ≤ k) :
    (validSets 2 h k).card = holeCount 2 h k := by
  rw [two_blocks_sets_card hmk hh hhm]
  by_cases ho : k%2=1
  · simp [holeCount,ho,small_test_two]
  · have hnk : ¬Nat.Coprime k 2 := by
      intro hc
      obtain ⟨a,ha⟩ := Nat.coprime_two_right.mp hc
      omega
    have hprev : Odd (k-1) := ⟨(k-1)/2,by omega⟩
    rcases (by omega : h=1 ∨ h=2) with rfl | rfl <;>
      simp [holeCount,ho,hnk,hprev,small_test_two]

private theorem count_three {h k : ℕ} (hh : 1 ≤ h) (hhm : h ≤ 3) (hmk : 3 ≤ k) :
    (validSets 3 h k).card = holeCount 3 h k + (if h=3 ∧ k%2=1 then 1 else 0) := by
  by_cases ho : k%2=1
  · rw [three_blocks_odd_sets_card hmk ho hh hhm]
    by_cases he : h=3
    · simp [holeCount,ho,he,small_test_three ho]
    · simp [holeCount,ho,he,small_test_three ho]
  · have hprev : (k-1)%2=1 := by omega
    rw [three_blocks_even_sets_card hh hhm hmk (by omega)]
    simp [holeCount,ho,small_test_three hprev]

/-- Exact number of k-AP-free subsets of [1,m*k-h] omitting m-1 points, for every m≥2. -/
theorem validSets_card_all {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmk : m ≤ k) : (validSets m h k).card =
      holeCount m h k + (if m=3 ∧ h=3 ∧ k%2=1 then 1 else 0) := by
  rcases (by omega : m=2 ∨ m=3 ∨ 4 ≤ m) with rfl | rfl | hfour
  · simpa using count_two hh hhm hmk
  · simpa using count_three hh hhm hmk
  · have hm3 : m ≠ 3 := by omega
    simpa [hm3] using validSets_card_closed hfour hh hhm hmk

end E142Rigidity

/- Periods of the coprimality indicator. -/

namespace E142MinPeriod

theorem squarefree_dvd_of_prime_dvd {Q T : ℕ} (hs : Squarefree Q)
    (h : ∀ p : ℕ, p.Prime → p ∣ Q → p ∣ T) : Q ∣ T := by
  by_cases ht : T = 0
  · simp [ht]
  rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff ht]
  intro p hp
  obtain ⟨hprime, hdvd⟩ := (Nat.mem_primeFactors_of_ne_zero hs.ne_zero).mp hp
  exact hprime.mem_primeFactors (h p hprime hdvd) ht

theorem prime_coprime_quotient {Q p : ℕ} (hs : Squarefree Q) (hp : p.Prime)
    (hd : p ∣ Q) : p.Coprime (Q/p) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  simpa only [Nat.mul_div_cancel' hd] using Nat.mul_dvd_mul_left p h

end E142MinPeriod


namespace E142MinPeriod

/-- A prime missing from the proposed period can divide the translate of an arbitrarily
    large integer that is coprime to the entire modulus. -/
theorem crt_witness {p R T b : ℕ} (hp : p.Prime) (hcop : p.Coprime R) (hmiss : ¬ p ∣ T) :
    ∃ n : ℕ, b ≤ n ∧ n.Coprime (p*R) ∧ p ∣ n+T := by
  have hR : 0 < R := by
    by_contra! h
    have hzero : R = 0 := by omega
    subst R
    exact hp.ne_one (by simpa using hcop)
  obtain ⟨x, hxp, hxR⟩ := Nat.chineseRemainder hcop (p - T%p) 1
  let n := x + b*(p*R)
  have hlarge : b ≤ n := by
    have hle := Nat.mul_le_mul_left b (show 1 ≤ p*R from Nat.mul_pos hp.pos hR)
    simpa only [Nat.mul_one] using hle.trans (Nat.le_add_left _ x)
  have shift {d : ℕ} (hd : d ∣ p*R) : n ≡ x [MOD d] := by
    simpa only [n, Nat.add_zero] using (dvd_mul_of_dvd_right hd b).modEq_zero_nat.add_left x
  have hnp := (shift (dvd_mul_right p R)).trans hxp
  have hnR := (shift (dvd_mul_left R p)).trans hxR
  have hdiv : p ∣ n+T := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      n+T ≡ (p - T%p) + T%p [MOD p] := hnp.add (Nat.mod_modEq T p).symm
      _ = p := Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le
      _ ≡ 0 [MOD p] := Nat.modulus_modEq_zero
  have hnp' : n.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr _).symm
    intro hd
    exact hmiss (by simpa using Nat.dvd_sub hdiv hd)
  have hnR' : n.Coprime R := Nat.coprime_iff_gcd_eq_one.mpr (by simpa using hnR.gcd_eq)
  exact ⟨n, hlarge, hnp'.mul_right hnR', hdiv⟩

end E142MinPeriod


namespace E142MinPeriod

/-- Beyond any starting point, the translations preserving coprimality with a
positive squarefree modulus are precisely its multiples. -/
theorem coprime_eventual_period_iff {Q T b : ℕ} (_hQ : 0 < Q) (hs : Squarefree Q) :
    (∀ n : ℕ, b ≤ n → (Nat.Coprime n Q ↔ Nat.Coprime (n+T) Q)) ↔ Q ∣ T := by
  constructor
  · intro hperiod
    apply squarefree_dvd_of_prime_dvd hs
    intro p hp hpQ
    by_contra hmiss
    have hfactor : p*(Q/p) = Q := Nat.mul_div_cancel' hpQ
    obtain ⟨n, hn, hunit, hdiv⟩ := crt_witness (b := b) hp (prime_coprime_quotient hs hp hpQ) hmiss
    rw [hfactor] at hunit
    have hunit' := (hperiod n hn).mp hunit
    have hf := Nat.dvd_gcd hdiv hpQ
    rw [hunit'.gcd_eq_one] at hf
    exact hp.not_dvd_one hf
  · intro hT n _
    exact (Nat.add_coprime_iff_left hT).symm

end E142MinPeriod

namespace E142MinPeriod

/-- The product of all primes through the last active step. -/
def countModulus (m h : ℕ) : ℕ := primorial (if h = m then m-1 else m)

theorem coprime_all_iff_primorial {u b : ℕ} :
    (∀ d : ℕ, 1 ≤ d → d ≤ b → Nat.Coprime u d) ↔ Nat.Coprime u (primorial b) := by
  constructor
  · intro hall
    by_contra hn
    obtain ⟨p, hp, hpu, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (hp.coprime_iff_not_dvd.mp (hall p hp.pos (hp.dvd_primorial_iff.mp hpQ)).symm) hpu
  · intro h d hd hdb
    by_contra hn
    obtain ⟨p, hp, hpu, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hpu, hp.dvd_primorial_iff.mpr ((Nat.le_of_dvd hd hpd).trans hdb)⟩ h

/-- All the prime divisors of a positive step at most `b` divide the primorial. -/
theorem coprime_add_of_primorial_dvd {u d b T : ℕ} (hd : 1 ≤ d) (hdb : d ≤ b)
    (hT : primorial b ∣ T) : Nat.Coprime u d ↔ Nat.Coprime (u+T) d := by
  apply not_iff_not.mp
  rw [Nat.Prime.not_coprime_iff_dvd, Nat.Prime.not_coprime_iff_dvd]
  have eqdvd (p : ℕ) (hp : p.Prime) (hpd : p ∣ d) : p ∣ u+T ↔ p ∣ u :=
    Nat.dvd_add_left ((hp.dvd_primorial_iff.mpr ((Nat.le_of_dvd hd hpd).trans hdb)).trans hT)
  constructor
  · rintro ⟨p, hp, hpu, hpd⟩
    exact ⟨p, hp, (eqdvd p hp hpd).mpr hpu, hpd⟩
  · rintro ⟨p, hp, hpu, hpd⟩
    exact ⟨p, hp, (eqdvd p hp hpd).mp hpu, hpd⟩

end E142MinPeriod

namespace E142MinPeriod

open E142Rigidity

/-- The count takes its full odd-branch value exactly at the specified
coprime residues. The even-branch counts cannot attain that value. -/
theorem holeCount_eq_marker_iff {m h k : ℕ} (hm : 4 ≤ m) (hh : 1 ≤ h) (_hhm : h ≤ m) :
    holeCount m h k = h ↔ smallStepsCoprime k m ∧ (h = m ∨ Nat.Coprime k m) := by
  classical
  by_cases ho : k % 2 = 1
  · rw [holeCount, if_pos ho]
    split
    · rename_i hp
      exact iff_of_true rfl hp
    · rename_i hp
      exact iff_of_false (by omega) hp
  · have hn : ¬smallStepsCoprime k m := by
      intro hs
      obtain ⟨v, hv⟩ := Nat.coprime_two_right.mp (hs 2 (by omega) (by omega))
      omega
    simp only [holeCount, if_neg ho, hn, false_and, iff_false]
    split_ifs <;> omega

end E142MinPeriod

namespace E142Rigidity

/-- For full-width deficits the last residue test is inactive in either parity. -/
theorem holeCount_of_residue_tests {m h k k' : ℕ} (hhm : h ≤ m) (hpar : k%2 = k'%2)
    (hsmall : smallStepsCoprime k m ↔ smallStepsCoprime k' m)
    (hprev : smallStepsCoprime (k-1) m ↔ smallStepsCoprime (k'-1) m)
    (htop : h < m → (Nat.Coprime k m ↔ Nat.Coprime k' m))
    (hptop : h < m → (Nat.Coprime (k-1) m ↔ Nat.Coprime (k'-1) m)) :
    holeCount m h k = holeCount m h k' := by
  classical
  unfold holeCount
  rw [hpar, propext hsmall, propext hprev]
  apply if_congr Iff.rfl
  · apply if_congr _ rfl rfl
    apply and_congr_right
    intro _
    by_cases he : h = m
    · exact ⟨fun _ => Or.inl he, fun _ => Or.inl he⟩
    · exact or_congr Iff.rfl (htop (lt_of_le_of_ne hhm he))
  · apply if_congr Iff.rfl _ rfl
    by_cases he : h = m
    · simp only [if_pos he]
    · simp only [if_neg he]
      exact if_congr (and_congr Iff.rfl (not_congr (hptop (lt_of_le_of_ne hhm he)))) rfl rfl

end E142Rigidity

namespace E142MinPeriod

open E142Period E142Rigidity

/-- The count has value `h` exactly on the reduced residues of the primorial. -/
theorem validSets_card_eq_iff_coprime {m h k : ℕ} (hm : 4 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmk : m ≤ k) :
    (validSets m h k).card = h ↔ Nat.Coprime k (countModulus m h) := by
  rw [validSets_card_closed hm hh hhm hmk, holeCount_eq_marker_iff hm hh hhm,
    countModulus, ← coprime_all_iff_primorial]
  by_cases he : h = m
  · simp only [he, if_true, true_or, and_true]
    exact ⟨fun H d hd hdm => H d hd (by omega), fun H d hd hdm => H d hd (by omega)⟩
  · simp only [he, if_false, false_or]
    constructor
    · rintro ⟨H, hm'⟩ d hd hdm
      rcases lt_or_eq_of_le hdm with hlt | rfl
      · exact H d hd hlt
      · exact hm'
    · exact fun H => ⟨fun d hd hdm => H d hd hdm.le, H m (by omega) le_rfl⟩

/-- A shift by any multiple of the primorial preserves every count. -/
theorem validSets_card_eq_add {m h k T : ℕ} (hm : 4 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmk : m ≤ k) (hT : countModulus m h ∣ T) :
    (validSets m h k).card = (validSets m h (k+T)).card := by
  let b := if h = m then m-1 else m
  change primorial b ∣ T at hT
  have hpred : m-1 ≤ b := by dsimp [b]; split_ifs <;> omega
  have htwo : 2 ∣ T := (Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ b)).trans hT
  have hpar : k%2 = (k+T)%2 := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd htwo]; simp
  have hsmall (u : ℕ) : smallStepsCoprime u m ↔ smallStepsCoprime (u+T) m := by
    constructor
    · intro H d hd hdm
      exact (coprime_add_of_primorial_dvd hd (by omega) hT).mp (H d hd hdm)
    · intro H d hd hdm
      exact (coprime_add_of_primorial_dvd hd (by omega) hT).mpr (H d hd hdm)
  have htop (u : ℕ) (hlt : h < m) : Nat.Coprime u m ↔ Nat.Coprime (u+T) m := by
    have hb : m ≤ b := by simp [b, hlt.ne]
    exact coprime_add_of_primorial_dvd (by omega) hb hT
  have hshift : k+T-1 = (k-1)+T := by omega
  rw [validSets_card_closed hm hh hhm hmk, validSets_card_closed hm hh hhm (by omega)]
  apply holeCount_of_residue_tests hhm hpar (hsmall k)
  · rw [hshift]
    exact hsmall (k-1)
  · exact htop k
  · rw [hshift]
    exact htop (k-1)

/-- At any starting point `b ≥ m`, a shift preserves all subsequent counts
exactly when it is divisible by the indicated primorial. -/
theorem validSets_card_period_iff {m h b T : ℕ} (hm : 4 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmb : m ≤ b) :
    (∀ k : ℕ, b ≤ k → (validSets m h k).card = (validSets m h (k+T)).card) ↔
      countModulus m h ∣ T := by
  constructor
  · intro H
    apply (coprime_eventual_period_iff (b := b) (primorial_pos _) (squarefree_primorial _)).mp
    intro k hbk
    calc
      Nat.Coprime k (countModulus m h) ↔ (validSets m h k).card = h :=
        (validSets_card_eq_iff_coprime hm hh hhm (hmb.trans hbk)).symm
      _ ↔ (validSets m h (k+T)).card = h := by rw [H k hbk]
      _ ↔ Nat.Coprime (k+T) (countModulus m h) := validSets_card_eq_iff_coprime hm hh hhm (by omega)
  · exact fun hT k hk => validSets_card_eq_add hm hh hhm (hmb.trans hk) hT

/-- For fixed `1 ≤ h ≤ m` and `4 ≤ m`, this is the least positive period of
the number of actual progression-free subsets as `k` ranges from `m` onward. -/
theorem validSets_card_least_period {m h : ℕ} (hm : 4 ≤ m) (hh : 1 ≤ h) (hhm : h ≤ m) :
    IsLeast {T : ℕ | 0 < T ∧ ∀ k : ℕ, m ≤ k →
      (validSets m h k).card = (validSets m h (k+T)).card} (countModulus m h) := by
  refine ⟨⟨primorial_pos _, (validSets_card_period_iff hm hh hhm le_rfl).mpr dvd_rfl⟩, ?_⟩
  intro T hT
  exact Nat.le_of_dvd hT.1 ((validSets_card_period_iff hm hh hhm le_rfl).mp hT.2)

end E142MinPeriod

namespace E142MinPeriod

open E142Period E142Rigidity

/-- At two blocks the full count is attained exactly on the units of the active modulus. -/
theorem two_blocks_marker {h k : ℕ} (hh : 1 ≤ h) (hhm : h ≤ 2) (hk : 2 ≤ k) :
    (validSets 2 h k).card = h ↔ Nat.Coprime k (countModulus 2 h) := by
  rw [two_blocks_sets_card hk hh hhm]
  rcases (by omega : h=1 ∨ h=2) with rfl | rfl
  · rw [show countModulus 2 1 = 2 by decide]
    by_cases hc : Nat.Coprime k 2 <;> simp [hc]
  · rw [show countModulus 2 2 = 1 by decide]
    simp

/-- With two blocks the width-one count records parity. The width-two count is constant. -/
theorem validSets_card_period_iff_two {h b T : ℕ} (hh : 1 ≤ h) (hhm : h ≤ 2) (hmb : 2 ≤ b) :
    (∀ k : ℕ, b ≤ k → (validSets 2 h k).card = (validSets 2 h (k+T)).card) ↔
      countModulus 2 h ∣ T := by
  rcases (by omega : h=1 ∨ h=2) with rfl | rfl
  · have count (k : ℕ) (hk : 2 ≤ k) : (validSets 2 1 k).card = k%2 := by
      rw [two_blocks_sets_card hk (by decide) (by decide)]
      simp only [show ¬(1=2) by decide, false_or, Nat.coprime_two_right, Nat.odd_iff]
      split <;> omega
    rw [show countModulus 2 1 = 2 by decide]
    constructor
    · intro H
      have he := H b le_rfl
      rw [count b hmb, count (b+T) (by omega)] at he
      omega
    · intro hT k hk
      rw [count k (by omega), count (k+T) (by omega)]
      omega
  · have count (k : ℕ) (hk : 2 ≤ k) : (validSets 2 2 k).card = 2 := by
      simpa using two_blocks_sets_card hk (show 1 ≤ 2 by decide) (show 2 ≤ 2 by decide)
    rw [show countModulus 2 2 = 1 by decide]
    exact ⟨fun _ => one_dvd T, fun _ k hk => (count k (by omega)).trans (count (k+T) (by omega)).symm⟩

end E142MinPeriod

namespace E142MinPeriod

open E142Period E142Rigidity

private theorem three_short_modulus {h : ℕ} (hs : h ≠ 3) : countModulus 3 h = 6 := by
  simpa only [countModulus, if_neg hs] using (show primorial 3 = 6 by decide)

/-- For three blocks, the distinguished value is four at full deficit
and the deficit itself otherwise. -/
theorem three_blocks_marker {h k : ℕ} (hh : 1 ≤ h) (hhm : h ≤ 3) (hk : 3 ≤ k) :
    (validSets 3 h k).card = (if h = 3 then 4 else h) ↔ Nat.Coprime k (countModulus 3 h) := by
  by_cases he : h = 3
  · subst h
    rw [if_pos rfl, show countModulus 3 3 = 2 by decide, Nat.coprime_two_right, Nat.odd_iff]
    by_cases ho : k % 2 = 1
    · rw [three_blocks_odd_sets_card hk ho hh hhm]
      simp [ho]
    · rw [three_blocks_even_sets_card hh hhm hk (by omega)]
      simp [ho]
  · rw [if_neg he, three_short_modulus he, show 6 = 2 * 3 by decide,
      Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.odd_iff]
    by_cases ho : k % 2 = 1
    · rw [three_blocks_odd_sets_card hk ho hh hhm, if_neg he]
      by_cases hc : Nat.Coprime k 3 <;> simp [ho, hc, show 0 ≠ h by omega]
      assumption
    · rw [three_blocks_even_sets_card hh hhm hk (by omega), if_neg he]
      simp only [ho, false_and, iff_false]
      split_ifs <;> omega

private theorem three_blocks_card_eq_add {h k T : ℕ} (hh : 1 ≤ h) (hhm : h ≤ 3)
    (hk : 3 ≤ k) (hT : countModulus 3 h ∣ T) :
    (validSets 3 h k).card = (validSets 3 h (k+T)).card := by
  have hshort (hs : h ≠ 3) : 6 ∣ T := by simpa only [three_short_modulus hs] using hT
  have htwo : 2 ∣ T := by
    by_cases he : h = 3
    · subst h
      exact hT
    · exact dvd_trans (by decide : 2 ∣ 6) (hshort he)
  have hthree (hs : h ≠ 3) : 3 ∣ T := dvd_trans (by decide : 3 ∣ 6) (hshort hs)
  by_cases ho : k % 2 = 1
  · rw [three_blocks_odd_sets_card hk ho hh hhm, three_blocks_odd_sets_card (by omega) (by omega) hh hhm]
    by_cases he : h = 3
    · simp [he]
    · simp only [Nat.add_coprime_iff_left (hthree he)]
  · rw [three_blocks_even_sets_card hh hhm hk (by omega), three_blocks_even_sets_card hh hhm (by omega) (by omega)]
    by_cases he : h = 3
    · simp [he]
    · simp only [show k+T-1 = k-1+T by omega, Nat.add_coprime_iff_left (hthree he)]

/-- Beyond any cutoff of at least three, the periods of the three-block
count are exactly the multiples of its primorial. -/
theorem validSets_card_period_iff_three {h b T : ℕ} (hh : 1 ≤ h) (hhm : h ≤ 3) (hmb : 3 ≤ b) :
    (∀ k : ℕ, b ≤ k → (validSets 3 h k).card = (validSets 3 h (k+T)).card) ↔
      countModulus 3 h ∣ T := by
  constructor
  · intro H
    apply (coprime_eventual_period_iff (b := b) (primorial_pos _) (squarefree_primorial _)).mp
    intro k hbk
    calc
      Nat.Coprime k (countModulus 3 h) ↔ (validSets 3 h k).card = (if h=3 then 4 else h) :=
        (three_blocks_marker hh hhm (by omega)).symm
      _ ↔ (validSets 3 h (k+T)).card = (if h=3 then 4 else h) := by rw [H k hbk]
      _ ↔ Nat.Coprime (k+T) (countModulus 3 h) := three_blocks_marker hh hhm (by omega)
  · exact fun hT k hbk => three_blocks_card_eq_add hh hhm (by omega) hT

end E142MinPeriod

namespace E142MinPeriod

open E142Period

/-- A single count value recognizes the reduced residues, including the extra
odd-length configuration in the three-block case `m=h=3`. -/
theorem validSets_card_marker_iff_all {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmk : m ≤ k) :
    (validSets m h k).card = (if m = 3 ∧ h = 3 then 4 else h) ↔
      Nat.Coprime k (countModulus m h) := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm'
  · simpa using two_blocks_marker hh hhm hmk
  · simpa using three_blocks_marker hh hhm hmk
  · simpa [show m ≠ 3 by omega] using validSets_card_eq_iff_coprime hm' hh hhm hmk

/-- The shifts preserving every count on any tail are the multiples of the
primorial, for every number of blocks `m ≥ 2`. -/
theorem validSets_card_period_iff_all {m h b T : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmb : m ≤ b) :
    (∀ k : ℕ, b ≤ k → (validSets m h k).card = (validSets m h (k+T)).card) ↔
      countModulus m h ∣ T := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm'
  · exact validSets_card_period_iff_two hh hhm hmb
  · exact validSets_card_period_iff_three hh hhm hmb
  · exact validSets_card_period_iff hm' hh hhm hmb

/-- The least positive period is the product of primes through `m` if `h<m`,
or through `m−1` if `h=m`. The result holds on every tail starting at `b ≥ m`. -/
theorem validSets_card_least_period_all {m h b : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhm : h ≤ m) (hmb : m ≤ b) :
    IsLeast {T : ℕ | 0 < T ∧ ∀ k : ℕ, b ≤ k →
      (validSets m h k).card = (validSets m h (k+T)).card} (countModulus m h) := by
  refine ⟨⟨primorial_pos _, (validSets_card_period_iff_all hm hh hhm hmb).mpr dvd_rfl⟩, ?_⟩
  intro T hT
  exact Nat.le_of_dvd hT.1 ((validSets_card_period_iff_all hm hh hhm hmb).mp hT.2)

end E142MinPeriod
