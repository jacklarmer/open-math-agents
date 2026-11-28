import FormalConjectures.ErdosProblems.«142»
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Dist
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Diagonal mixed van der Waerden numbers near the preceding prime

For a prime p maximal among primes at most k, put g = k-p. If 40000^40 ≤ k
and 1 ≤ g with g^5 ≤ k, the diagonal mixed van der Waerden number is
(k-1)p+3. The final two theorems give the explicit threshold and its
eventual form. The arithmetic progression definitions are imported from
the pinned upstream formal-conjectures project.
-/

-- SubBase
section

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

end

-- MRSTBase
section

/- Row coordinates for the Maran–Reddy–Sharma–Tripathi board. -/

namespace E142MRST

def row (k x : ℕ) : ℕ := (x-1)/k

end E142MRST

end

-- RowGeometry
section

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

end

-- Reserve
section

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

end

-- Route
section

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

end

-- PickMissing
section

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

end

-- ReserveExtra
section

/- Row representatives and bounded positive divisor certificates at arbitrary surplus. -/

namespace E142MRST

theorem reserve_rows_extra {H : Finset ℕ} {k p c L g : ℕ}
    (occupied : ∀ t < L, ∃ x ∈ H, row k x = t) (hcard : H.card ≤ L+g) :
    ∃ rep : ℕ → ℕ, (∀ t < L, rep t ∈ H ∧ row k (rep t) = t ∧
      ((∃ x ∈ H, row k x = t ∧ x%p = c) → rep t % p = c)) ∧
      (H \ (Finset.range L).image rep).card ≤ g := by
  classical
  have pick (t : ℕ) (ht : t < L) :
      ∃ r ∈ H, row k r = t ∧ ((∃ x ∈ H, row k x = t ∧ x%p = c) → r%p = c) := by
    by_cases h : ∃ x ∈ H, row k x = t ∧ x%p = c
    · obtain ⟨x, hx, hr, hc⟩ := h
      exact ⟨x, hx, hr, fun _ => hc⟩
    · obtain ⟨x, hx, hr⟩ := occupied t ht
      exact ⟨x, hx, hr, fun he => (h he).elim⟩
  let rep (t : ℕ) := if ht : t < L then (pick t ht).choose else 0
  have spec (t : ℕ) (ht : t < L) : rep t ∈ H ∧ row k (rep t) = t ∧
      ((∃ x ∈ H, row k x = t ∧ x%p = c) → rep t % p = c) := by
    simpa only [rep, dif_pos ht] using (pick t ht).choose_spec
  refine ⟨rep, spec, ?_⟩
  have sub : (Finset.range L).image rep ⊆ H := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact (spec t (Finset.mem_range.mp ht)).1
  have inj : Set.InjOn rep (↑(Finset.range L) : Set ℕ) := by
    intro t ht u hu he
    exact (spec t (Finset.mem_range.mp ht)).2.1.symm.trans
      ((congrArg (row k) he).trans (spec u (Finset.mem_range.mp hu)).2.1)
  rw [Finset.card_sdiff_of_subset sub, Finset.card_image_of_injOn inj, Finset.card_range]
  omega

/-- The distances of the reserve extras and the two neighboring representatives
yield a divisor certificate once zero and out-of-board distances are discarded. -/
theorem divisor_certificate_of_routes {N s g x own neighbor : ℕ} {E : Finset ℕ}
    (hx : x ≤ N) (he : E.card ≤ g)
    (route : ∀ d, 1 ≤ d → d ≤ s → ∃ z ∈ Finset.Icc 1 N, 0 < Nat.dist z x ∧
      d ∣ Nat.dist z x ∧ (z ∈ E ∨ z = own ∨ z = neighbor)) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card ≤ g+2 ∧
      ∀ d, 1 ≤ d → d ≤ s → ∃ u ∈ S, d ∣ u := by
  classical
  let T := insert own (insert neighbor E)
  let U := T.image (fun z => Nat.dist z x)
  let S := U ∩ Finset.Icc 1 N
  have ht : T.card ≤ g+2 := by
    have h₁ := Finset.card_insert_le own (insert neighbor E)
    have h₂ := Finset.card_insert_le neighbor E
    dsimp [T]
    omega
  have hu : U.card ≤ T.card := Finset.card_image_le
  refine ⟨S, Finset.inter_subset_right,
    (Finset.card_mono (show S ⊆ U from Finset.inter_subset_left)).trans (hu.trans ht), ?_⟩
  intro d hd hds
  obtain ⟨z, hz, hpos, hdiv, hr⟩ := route d hd hds
  have hzT : z ∈ T := by
    simp only [T, Finset.mem_insert]
    tauto
  have hzU : Nat.dist z x ∈ U := Finset.mem_image.mpr ⟨z,hzT,rfl⟩
  have hzN := (Finset.mem_Icc.mp hz).2
  have hub : Nat.dist z x ≤ N := by unfold Nat.dist; omega
  exact ⟨Nat.dist z x, Finset.mem_inter.mpr ⟨hzU, Finset.mem_Icc.mpr ⟨hpos,hub⟩⟩, hdiv⟩

end E142MRST

end

-- RaysExtra
section

/- # Rays with g short-side steps in progressions of length p+g -/
namespace E142MRST
open E142Sublinear

private theorem extra_index {p g N x d a c : ℕ} {H : Finset ℕ} (hp : p.Prime)
    (hits : Hits (p+g) N H) (miss : x ∉ H) (ha : 1 ≤ a) (hd : 0 < d) (hdp : d < p)
    (hc : g ≤ c) (hcp : c < p) (e : x = a+c*d) (hend : a+(p+g-1)*d ≤ N) :
    ∃ i < p+g, a+i*d ∈ H ∧ (a+i*d)%p ≠ x%p ∧
      0 < Nat.dist (a+i*d) x ∧ d ∣ Nat.dist (a+i*d) x ∧
      Nat.dist (a+i*d) x ≤ (p-1)*d := by
  obtain ⟨i, hi, hz⟩ := hits a d ha hd hend
  have hdis : Nat.dist (a+i*d) x = Nat.dist i c*d := by
    rw [e, Nat.dist_add_add_left, Nat.dist_mul_right]
  have hpos := Nat.dist_pos_of_ne (show a+i*d ≠ x from fun h => miss (h ▸ hz))
  have ht0 : 0 < Nat.dist i c := by
    by_contra! h
    rw [show Nat.dist i c = 0 by omega, Nat.zero_mul] at hdis
    omega
  have htp : Nat.dist i c < p := by unfold Nat.dist; omega
  refine ⟨i, hi, hz, ?_, hpos, ?_, ?_⟩
  · intro eq
    have heq : a+i*d ≡ x [MOD p] := eq
    have div : p ∣ Nat.dist (a+i*d) x := by
      rcases le_total (a+i*d) x with h | h
      · rw [Nat.dist_eq_sub_of_le h]
        exact (Nat.modEq_iff_dvd' h).mp heq
      · rw [Nat.dist_eq_sub_of_le_right h]
        exact (Nat.modEq_iff_dvd' h).mp heq.symm
    rw [hdis] at div
    rcases hp.dvd_mul.mp div with ht | hd'
    · exact htp.not_ge (Nat.le_of_dvd ht0 ht)
    · exact hdp.not_ge (Nat.le_of_dvd hd hd')
  · rw [hdis]
    exact dvd_mul_left _ _
  · rw [hdis]
    exact Nat.mul_le_mul_right d (by omega)

theorem ray_extra_right {p g s N x d : ℕ} {H : Finset ℕ} (hp : p.Prime)
    (hits : Hits (p+g) N H) (miss : x ∉ H) (hgp : g < p) (hgs : g*s ≤ p)
    (hsp : s < p) (hx : p+1 ≤ x) (hspace : x+s*p ≤ N) (hd : 0 < d) (hds : d ≤ s) :
    ∃ z ∈ H, x-g*d ≤ z ∧ z ≤ x+(p-1)*d ∧ z%p ≠ x%p ∧
      0 < Nat.dist z x ∧ d ∣ Nat.dist z x ∧ Nat.dist z x ≤ (p-1)*d ∧
      (z < x → Nat.dist z x ≤ g*d) ∧ g*d ≤ p := by
  have hsum : (p+g-1)*d = g*d+(p-1)*d := by rw [← Nat.add_mul]; congr 1; omega
  have hshort := (Nat.mul_le_mul_left g hds).trans hgs
  have hlen : (p-1)*d ≤ s*p := by
    rw [Nat.mul_comm s p]
    exact Nat.mul_le_mul (by omega) hds
  obtain ⟨i,hi,hz,hr,hpos,hdiv,hmax⟩ := extra_index (a:=x-g*d) (c:=g) hp hits miss
    (by omega) hd (by omega) (by omega) hgp (by omega) (by omega)
  have him := Nat.mul_le_mul_right d (show i ≤ p+g-1 by omega)
  refine ⟨_, hz, by omega, by omega, hr, hpos, hdiv, hmax, ?_, hshort⟩
  intro behind
  rw [Nat.dist_eq_sub_of_le behind.le]
  omega

theorem ray_extra_left {p g s N x d : ℕ} {H : Finset ℕ} (hp : p.Prime)
    (hits : Hits (p+g) N H) (miss : x ∉ H) (hgp : g < p) (hgs : g*s ≤ p)
    (hsp : s < p) (hx : s*p < x) (hspace : x+g*s ≤ N) (hd : 0 < d) (hds : d ≤ s) :
    ∃ z ∈ H, x-(p-1)*d ≤ z ∧ z ≤ x+g*d ∧ z%p ≠ x%p ∧
      0 < Nat.dist z x ∧ d ∣ Nat.dist z x ∧ Nat.dist z x ≤ (p-1)*d ∧
      (x < z → Nat.dist z x ≤ g*d) ∧ g*d ≤ p := by
  have hsum : (p+g-1)*d = g*d+(p-1)*d := by rw [← Nat.add_mul]; congr 1; omega
  have hshort := Nat.mul_le_mul_left g hds
  have hlen : (p-1)*d ≤ s*p := by
    rw [Nat.mul_comm s p]
    exact Nat.mul_le_mul (by omega) hds
  obtain ⟨i,hi,hz,hr,hpos,hdiv,hmax⟩ := extra_index (a:=x-(p-1)*d) (c:=p-1) hp hits miss
    (by omega) hd (by omega) (by omega) (by omega) (by omega) (by omega)
  have him := Nat.mul_le_mul_right d (show i ≤ p+g-1 by omega)
  refine ⟨_, hz, by omega, by omega, hr, hpos, hdiv, hmax, ?_, hshort.trans hgs⟩
  intro behind
  rw [Nat.dist_eq_sub_of_le_right behind.le]
  omega

end E142MRST

end

-- GenericGeometry
section

/- A small set of divisors forced by a missing interior residue for general progression lengths. -/

namespace E142MRST
open E142Sublinear

theorem missing_divisor_certificate {p g s N L a z : ℕ} {H : Finset ℕ}
    (hp : p.Prime) (hgp : g < p) (hs : 0 < s) (hsp : s < p) (hgs : g*s ≤ p)
    (hlen : L*(p+g) ≤ N) (hh : H.card ≤ L+g) (hb : H ⊆ Finset.Icc 1 N)
    (hits : Hits (p+g) N H) (ha : 1≤a) (hl : a+(s-1)*p≤N)
    (seed : ∀ i<s, a+i*p∈H)
    (hzr : z%p=a%p) (hlo : p+1≤z) (hhi : z+p≤N) (hz : z∉H) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card ≤ g+2 ∧
      ∀ d, 1 ≤ d → d ≤ s → ∃ u ∈ S, d ∣ u := by
  obtain ⟨x,y,hxr,hyr,hxm,hyH,hxp,hxN,hor⟩ :=
    pick_missing H hp.pos hs ha hl seed hzr hlo hhi hz
  have hocc : ∀ t<L, ∃ u∈H, row (p+g) u=t := by
    apply occupied_of_hits (p:=L+1) (by omega) (by simpa using hlen) hits
  obtain ⟨rep,hspec,he⟩ := reserve_rows_extra (p:=p) (c:=x%p) hocc hh
  have hr : Preferred H L (p+g) p x rep := hspec
  have hy := Finset.mem_Icc.mp (hb hyH)
  have hres : y%p=x%p := hyr.trans hxr.symm
  have hds (d : ℕ) (hd : d ≤ s) : (p-1)*d ≤ s*p :=
    (Nat.mul_le_mul (Nat.sub_le p 1) hd).trans_eq (Nat.mul_comm _ _)
  rcases hor with ⟨_,hxy,hstrip⟩ | ⟨_,hyx,hstrip⟩
  · apply divisor_certificate_of_routes (own:=rep (row (p+g) x))
      (neighbor:=rep (row (p+g) x-1)) (x:=x) (by omega) he
    intro d hd hstep
    obtain ⟨u,hu,h₁,h₂,hm,hpos,hdiv,_,_,hgd⟩ :=
      ray_extra_right hp hits hxm hgp hgs hsp hxp (by omega) hd hstep
    have hpu := (Finset.mem_Icc.mp (hb hu)).1
    have hd' := hds d hstep
    obtain hc | hc | hc := route_right hp.pos (by omega) (by omega) hpu hu hr hm
      (by omega) (by omega) hres (fun w hw hy' hmod => hstrip w hw hy' (hmod.trans hxr))
    · exact ⟨u,hb hu,hpos,hdiv,Or.inl hc⟩
    · exact ⟨u,hb hu,hpos,hdiv,Or.inr (Or.inl hc.1)⟩
    · exact ⟨u,hb hu,hpos,hdiv,Or.inr (Or.inr hc.1)⟩
  · apply divisor_certificate_of_routes (own:=rep (row (p+g) x))
      (neighbor:=rep (row (p+g) x+1)) (x:=x) (by omega) he
    intro d hd hstep
    obtain ⟨u,hu,h₁,h₂,hm,hpos,hdiv,_,_,hgd⟩ :=
      ray_extra_left hp hits hxm hgp hgs hsp (by omega) (by omega) hd hstep
    have hpu := (Finset.mem_Icc.mp (hb hu)).1
    have hd' := hds d hstep
    obtain hc | hc | hc := route_left hp.pos (by omega) (by omega) hy.1 hpu hu hr hm
      (by omega) (by omega) hres (fun w hy' hw hmod => hstrip w hy' hw (hmod.trans hxr))
    · exact ⟨u,hb hu,hpos,hdiv,Or.inl hc⟩
    · exact ⟨u,hb hu,hpos,hdiv,Or.inr (Or.inl hc.1)⟩
    · exact ⟨u,hb hu,hpos,hdiv,Or.inr (Or.inr hc.1)⟩

end E142MRST

end

-- RayCountBound
section

/- # A finite set covering the divisors up to a cutoff -/

namespace E142MRST

/-- An exponential comparison suffices to verify an LCM lower bound. -/
theorem lt_lcmUpto_of_mul_lt_two_pow {s B : ℕ} (h : (s+1)*B < 2^s) :
    B < Nat.lcmUpto s :=
  Nat.lt_of_mul_lt_mul_left (h.trans_le (Chebyshev.two_pow_le_mul_lcmUpto s))

theorem lcmUpto_le_pow_of_cover {s N b : ℕ} {S : Finset ℕ} (hN : 0 < N)
    (hS : S ⊆ Finset.Icc 1 N) (hcard : S.card ≤ b)
    (covers : ∀ d, 1 ≤ d → d ≤ s → ∃ z ∈ S, d ∣ z) :
    Nat.lcmUpto s ≤ N^b := by
  have hdvd : Nat.lcmUpto s ∣ ∏ z ∈ S, z := by
    apply Finset.lcm_dvd
    intro d hd
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hd
    obtain ⟨z,hz,hdz⟩ := covers d hl hr
    exact hdz.trans (Finset.dvd_prod_of_mem id hz)
  have hpos : 0 < ∏ z ∈ S, z :=
    Finset.prod_pos fun z hz => (Finset.mem_Icc.mp (hS hz)).1
  calc
    _ ≤ ∏ z ∈ S, z := Nat.le_of_dvd hpos hdvd
    _ ≤ N^S.card := Finset.prod_le_pow_card S id N fun z hz => (Finset.mem_Icc.mp (hS hz)).2
    _ ≤ N^b := Nat.pow_le_pow_right hN hcard

end E142MRST

end

-- GenericInterior
section

/- # An LCM criterion forcing all interior sites of the seed residue -/

namespace E142MRST
open E142Sublinear

theorem interior_marked_of_lcm {p g s N L a z : ℕ} {H : Finset ℕ}
    (hp : p.Prime) (hgp : g < p) (hs : 0 < s) (hsp : s < p) (hgs : g*s ≤ p)
    (hlen : L*(p+g) ≤ N) (hh : H.card ≤ L+g) (hb : H ⊆ Finset.Icc 1 N)
    (hits : Hits (p+g) N H) (ha : 1≤a) (hl : a+(s-1)*p≤N)
    (seed : ∀ i<s, a+i*p∈H) (hlarge : N^(g+2) < Nat.lcmUpto s)
    (hzr : z%p=a%p) (hlo : p+1≤z) (hhi : z+p≤N) : z∈H := by
  by_contra hz
  obtain ⟨S,hS,hc,hd⟩ :=
    missing_divisor_certificate hp hgp hs hsp hgs hlen hh hb hits ha hl seed hzr hlo hhi hz
  exact hlarge.not_ge (lcmUpto_le_pow_of_cover (by omega : 0 < N) hS hc hd)

end E142MRST

end

-- FinalCountGeneral
section

/- # Terminal count at arbitrary ray length -/

namespace E142MRST
open E142Sublinear

/-- The common interior class contributes k−3 sites. The progressions starting at
1, 2, and 3 contribute distinct extras at the endpoint (k−1)p+3. -/
theorem terminal_count_general {p k N a : ℕ} {H : Finset ℕ} (hp : 4 ≤ p) (hk : 3 ≤ k)
    (hn : N=(k-1)*p+3) (hits : Hits k N H)
    (interior : ∀ z, z%p=a%p → p+1≤z → z+p≤N → z∈H) : k ≤ H.card := by
  classical
  have hp0 : 0 < p := by omega
  let r := if a%p=0 then p else a%p
  have hamod := Nat.mod_lt a hp0
  have hr : 1 ≤ r ∧ r ≤ p ∧ r%p=a%p := by
    by_cases h : a%p=0
    · simp [r,h]
      omega
    · simp [r,h,Nat.mod_eq_of_lt hamod]
      omega
  let B := (Finset.Icc 1 (k-3)).image (fun i => r+i*p)
  have inj : Function.Injective (fun i => r+i*p) := fun _ _ hij =>
    Nat.mul_right_cancel hp0 (Nat.add_left_cancel hij)
  have hcard : B.card=k-3 := by simp [B, Finset.card_image_of_injective _ inj]
  have hsize : (k-2)*p+p=(k-1)*p := by rw [← Nat.succ_mul, show (k-2).succ=k-1 by omega]
  have hB : B ⊆ H := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    have hlo' : p ≤ i*p := by simpa using Nat.mul_le_mul_right p hlo
    have hhi' : i*p+p ≤ (k-2)*p := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right p (show i+1 ≤ k-2 by omega)
    apply interior
    · simpa using hr.2.2
    · omega
    · omega
  have extra (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ 3) :
      ∃ y ∈ H, y%p=b ∧ y∉B := by
    have hbp : b < p := by omega
    by_cases hbr : b=r
    · subst b
      refine ⟨r+(k-2)*p, interior _ (by simpa using hr.2.2) ?_ ?_,
        by simp [Nat.mod_eq_of_lt hbp], ?_⟩
      · have hmul : p ≤ (k-2)*p := by simpa using Nat.mul_le_mul_right p (show 1≤k-2 by omega)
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
      have hfit : b+(k-1)*p ≤ N := by omega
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
  have hsub : insert x (insert y (insert z B)) ⊆ H :=
    Finset.insert_subset hx (Finset.insert_subset hy (Finset.insert_subset hz hB))
  have hfinal := Finset.card_le_card hsub
  simp [Finset.card_insert_of_notMem,hxy,hxz,hyz,hxn,hyn,hzn,hcard] at hfinal
  omega

end E142MRST

end

-- CoverBridge
section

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

end

-- MixedColorBase
section

/- # Small transversals for arithmetic progressions in an interval -/

namespace E142Sublinear

/-- The interval admits a transversal of size at most `k - 1` for its length-`k` progressions. -/
def SmallCover (k N : ℕ) : Prop :=
  ∃ B ⊆ Finset.Icc 1 N, B.card ≤ k - 1 ∧ Hits k N B

end E142Sublinear

end

-- MixedR
section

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

end

-- MixedOrder
section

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

end

-- mixedcolor
section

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

end

-- GenericW2
section

/- # Exact hitting-set obstructions for the diagonal mixed threshold -/
namespace E142MRST
open E142Sublinear

theorem w2_upper_of_no_exact_cover {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N)
    (noHit : ∀ H ⊆ Finset.Icc 1 N, H.card = k-1 → ¬ Hits k N H) :
    w2Diagonal k ≤ N := by
  rw [w2Diagonal_eq_mixedThreshold hk, mixedThreshold_le_iff_no_smallCover hk]
  rintro ⟨B, hB, hc, hit⟩
  obtain ⟨H,hH,hcard,hHits⟩ := pad_cover (by omega : k-1 ≤ N) hB hc hit
  exact noHit H hH hcard hHits

theorem w2_eq_of_lower_no_exact_cover {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N)
    (lower : N ≤ w2Diagonal k)
    (noHit : ∀ H ⊆ Finset.Icc 1 N, H.card = k-1 → ¬ Hits k N H) :
    w2Diagonal k = N :=
  le_antisymm (w2_upper_of_no_exact_cover hk hN noHit) lower

end E142MRST

end

-- Mixed31Construction
section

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

end

-- GeneralLower
section

/- # Reflected prime-spacing construction for diagonal mixed van der Waerden numbers

Maran, Reddy, Sharma and Tripathi, *A class of mixed van der Waerden numbers*,
Theorem 2.1, Case I, p. 888. Their lower coloring, reflected in the interval, is
verified below for any prime strictly below the progression length.
https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf
-/

namespace E142PrimeLower
open E142Sublinear

def primeHoles (p k : ℕ) : Finset ℕ :=
  insert (p*(k-1)+2) ((Finset.Icc 1 (k-2)).image (fun j => j*p+1))

private lemma atMultiple {p k j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ k-2) :
    j*p+1 ∈ primeHoles p k :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨h₁,h₂⟩))

private lemma atEndpoint (p k : ℕ) : p*(k-1)+2 ∈ primeHoles p k :=
  Finset.mem_insert_self _ _

lemma primeHoles_subset (p k : ℕ) :
    primeHoles p k ⊆ Finset.Icc 1 (p*(k-1)+2) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_Icc.mpr (by omega)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    have hmax := (Finset.mem_Icc.mp hj).2
    have hbound := Nat.mul_le_mul_right p (show j ≤ k-1 by omega)
    rw [Nat.mul_comm (k-1) p] at hbound
    exact Finset.mem_Icc.mpr (by omega)

lemma primeHoles_card {p k : ℕ} (hp : 0 < p) (hk : 2 ≤ k) :
    (primeHoles p k).card = k-1 := by
  have inj : Function.Injective (fun j : ℕ => j*p+1) := fun _ _ eq =>
    Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel eq)
  have notMem : p*(k-1)+2 ∉ (Finset.Icc 1 (k-2)).image (fun j => j*p+1) := by
    rintro h
    obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp h
    have hj'' := (Finset.mem_Icc.mp hj).2
    have bound := Nat.mul_le_mul_right p (show j ≤ k-1 by omega)
    rw [Nat.mul_comm (k-1) p] at bound
    omega
  simp [primeHoles, Finset.card_insert_of_notMem notMem, Finset.card_image_of_injective _ inj,
    Nat.card_Icc]
  omega

theorem primeHoles_hits {p k : ℕ} (hp : p.Prime) (hpk : p < k) :
    Hits k (p*(k-1)+2) (primeHoles p k) := by
  intro s d hs hd he
  have hp2 := hp.two_le
  have hdp : d ≤ p := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (k-1) (show p+1 ≤ d by omega)
    rw [Nat.mul_succ, Nat.mul_comm (k-1) p] at hmul
    omega
  rcases eq_or_lt_of_le hdp with rfl | hlt
  · rw [Nat.mul_comm (k-1) d] at he
    rcases (show s=1 ∨ s=2 by omega) with rfl | rfl
    · refine ⟨1, by omega, ?_⟩
      simpa [Nat.add_comm] using (atMultiple (p:=d) (k:=k) (j:=1) (by omega) (by omega))
    · refine ⟨k-1, by omega, ?_⟩
      simpa [Nat.mul_comm, Nat.add_comm] using atEndpoint d k
  · obtain ⟨i, hi, hip, hmod⟩ := E142Mixed31.exists_one_mod hp hd hlt s
    let u := s+i*d
    let j := u/p
    have hu : u = j*p+1 := by
      have eq := Nat.mod_add_div u p
      change u%p=1 at hmod
      rw [hmod, Nat.mul_comm p _, Nat.add_comm] at eq
      exact eq.symm
    have hupos : 1 < u := by
      have := Nat.mul_pos hi hd
      dsimp [u]
      omega
    have hjpos : 1 ≤ j := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hz
      rw [hz, Nat.zero_mul] at hu
      omega
    by_cases hj : j ≤ k-2
    · refine ⟨i, by omega, ?_⟩
      change u ∈ primeHoles p k
      rw [hu]
      exact atMultiple hjpos hj
    have hiend := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    have humax : u ≤ p*(k-1)+2 := by dsimp [u]; omega
    have hjlim : j ≤ k-1 := by
      by_contra! h
      have bound := Nat.mul_le_mul_right p (show (k-1)+1 ≤ j by omega)
      rw [Nat.succ_mul, Nat.mul_comm (k-1) p] at bound
      omega
    have hue : u = p*(k-1)+1 := by
      simpa only [show j=k-1 by omega, Nat.mul_comm (k-1) p] using hu
    by_cases hiLast : i = k-1
    · have hkp : k-1 = p := by omega
      have hstart : s+p*d = p*p+1 := by simpa only [u, hiLast, hkp] using hue
      have hsrep : s = (p-d)*p+1 := by rw [Nat.sub_mul, Nat.mul_comm d p]; omega
      refine ⟨0, by omega, ?_⟩
      simp only [Nat.zero_mul, Nat.add_zero, hsrep]
      exact atMultiple (by omega) (by omega)
    · have hle := Nat.mul_le_mul_right d (show i+1 ≤ k-1 by omega)
      rw [Nat.succ_mul] at hle
      have huNext : u+d ≤ p*(k-1)+2 := by dsimp [u]; omega
      refine ⟨i+1, by omega, ?_⟩
      rw [Nat.succ_mul, ← Nat.add_assoc]
      change u+d ∈ primeHoles p k
      rw [show u+d=p*(k-1)+2 by omega]
      exact atEndpoint p k

theorem general_r_lower {p k : ℕ} (hp : p.Prime) (hpk : p < k) :
    p*(k-1)+2-(k-1) ≤ Erdos142.r k (p*(k-1)+2) :=
  E142Mixed31.lower_of_hitting (by have := hp.two_le; omega) (primeHoles p k)
    (primeHoles_subset _ _) (primeHoles_card hp.pos (by have := hp.two_le; omega))
    (primeHoles_hits hp hpk)

theorem general_w2_lower {p k : ℕ} (hp : p.Prime) (hpk : p < k) :
    p*(k-1)+3 ≤ w2Diagonal k := by
  have hp2 := hp.two_le
  by_contra! hb
  have ⟨h₁,h₂⟩ := (w2Diagonal_le_iff_r (by omega : 2 ≤ k)).mp
    (show w2Diagonal k ≤ p*(k-1)+2 by omega)
  have h₃ := general_r_lower hp hpk
  omega

end E142PrimeLower

end

-- GenericEndgame
section

/- Convert a seed and its numerical divisor bound to the exact mixed van der Waerden number. -/

namespace E142MRST
open E142Sublinear

theorem w2_upper_of_general_seed {p g s N : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p)
    (hgp : g < p) (hs : 0 < s) (hsp : s < p) (hgs : g*s ≤ p)
    (hn : N=(p+g-1)*p+3) (hlarge : N^(g+2) < Nat.lcmUpto s)
    (makeSeed : ∀ (H : Finset ℕ), H⊆Finset.Icc 1 N → H.card=p+g-1 →
      Hits (p+g) N H → ∃ a, ∀ i<s, a+i*p∈H) : w2Diagonal (p+g) ≤ N := by
  have hkp : (p+g-1)*p+p = (p+g)*p := by
    rw [← Nat.succ_mul, show (p+g-1).succ = p+g by omega]
  have hpk : (p-1)*(p+g)+(p+g) = (p+g)*p := by
    rw [← Nat.succ_mul, show (p-1).succ = p by omega, Nat.mul_comm]
  have hlen : (p-1)*(p+g) ≤ N := by omega
  have hN : p+g ≤ N := by
    have hbase := Nat.mul_le_mul_left (p+g-1) (show 1≤p by omega)
    rw [Nat.mul_one] at hbase
    omega
  apply w2_upper_of_no_exact_cover (by omega) hN
  intro H hb hc hh
  obtain ⟨a,seed⟩ := makeSeed H hb hc hh
  have hstart := seed 0 hs
  simp only [Nat.zero_mul,Nat.add_zero] at hstart
  have ha := (Finset.mem_Icc.mp (hb hstart)).1
  have hstop := (Finset.mem_Icc.mp (hb (seed (s-1) (by omega)))).2
  have hcount := terminal_count_general (k:=p+g) (a:=a) hp4 (by omega) hn hh (by
    intro z hzr hlo hhi
    exact interior_marked_of_lcm hp hgp hs hsp hgs hlen (by omega) hb hh ha hstop seed
      hlarge hzr hlo hhi)
  omega

theorem w2_eq_of_general_seed {p g s N : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p)
    (hg : 0 < g) (hgp : g < p) (hs : 0 < s) (hsp : s < p) (hgs : g*s ≤ p)
    (hn : N=(p+g-1)*p+3) (hlarge : N^(g+2) < Nat.lcmUpto s)
    (makeSeed : ∀ (H : Finset ℕ), H⊆Finset.Icc 1 N → H.card=p+g-1 →
      Hits (p+g) N H → ∃ a, ∀ i<s, a+i*p∈H) : w2Diagonal (p+g) = N := by
  apply Nat.le_antisymm (w2_upper_of_general_seed hp hp4 hgp hs hsp hgs hn hlarge makeSeed)
  rw [hn,Nat.mul_comm (p+g-1) p]
  exact E142PrimeLower.general_w2_lower hp (by omega)

end E142MRST

end

-- VariableGrowth
section

/- # A fourth-root divisor cutoff for growing prime gaps

Write u for the integer fortieth root of k. The admissible gap is O(u^8)
while the cutoff is at least u^10. The elementary inequality u+1 ≤ 2^u
absorbs the polynomial size of the interval into the remaining power of u.
-/
namespace E142MRST
open Filter

theorem variable_growth_at {k p g : ℕ} (hk : 40000^40 ≤ k) (hkg : p+g=k)
    (hg : 1 ≤ g) (hgk : g^5 ≤ k) :
    let s := Nat.nthRoot 4 k
    let N := (k-1)*p+3
    3 < p ∧ g < p ∧ 0 < s ∧ s < p ∧ g*s ≤ p ∧ N^(g+2) < Nat.lcmUpto s := by
  let u := Nat.nthRoot 40 k
  let s := Nat.nthRoot 4 k
  let A := (u+1)^40
  let N := (k-1)*p+3
  change 3 < p ∧ g < p ∧ 0 < s ∧ s < p ∧ g*s ≤ p ∧ N^(g+2) < Nat.lcmUpto s
  have hu : 40000 ≤ u := (Nat.le_nthRoot_iff (by decide : 40 ≠ 0)).mpr hk
  have huk : u^40 ≤ k := Nat.pow_nthRoot_le (Or.inl (by decide : 40 ≠ 0))
  have hka : k < A := Nat.lt_pow_nthRoot_add_one (by decide : 40 ≠ 0) k
  have hus : u^10 ≤ s := by
    apply (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr
    simpa only [← pow_mul] using huk
  have hsk : s^4 ≤ k := Nat.pow_nthRoot_le (Or.inl (by decide : 4 ≠ 0))
  have gs : g ≤ s := (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr
    ((Nat.pow_le_pow_right hg (by decide : 4 ≤ 5)).trans hgk)
  have hs4 : 4 ≤ s := by
    have h := Nat.le_self_pow (by decide : 10 ≠ 0) u
    omega
  have hsq : s ≤ s^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hquad : 4*s^2 ≤ s^4 := by
    calc 4*s^2 ≤ s^2*s^2 := Nat.mul_le_mul_right _ (by omega)
      _ = s^4 := by ring
  have hsqp : s^2 ≤ p := by omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · simpa only [pow_two] using (Nat.mul_le_mul_right s gs).trans (by simpa [pow_two] using hsqp)
  apply lt_lcmUpto_of_mul_lt_two_pow
  have gsmall : g < (u+1)^8 := by
    by_contra! h
    have hg₁ := Nat.pow_le_pow_left h 5
    rw [← pow_mul] at hg₁
    exact hka.not_ge (hg₁.trans hgk)
  have gbound : g ≤ 256*u^8 := by
    calc g ≤ (u+1)^8 := gsmall.le
      _ ≤ (2*u)^8 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have hu8 : 0 < u^8 := pow_pos (by omega) _
  have he : 120*u*(g+3) < s := by
    calc 120*u*(g+3) ≤ 120*u*(259*u^8) := Nat.mul_le_mul_left _ (by omega)
      _ = 31080*u^9 := by ring
      _ < u*u^9 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = u^10 := by ring
      _ ≤ s := hus
  have ha : 4 ≤ A := by omega
  have hcube : A^2+3 ≤ A^3 := by
    have h₂ : A ≤ A^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    calc A^2+3 ≤ 2*A^2 := by omega
      _ ≤ A*A^2 := Nat.mul_le_mul_right _ (by omega)
      _ = A^3 := by ring
  have hN : N ≤ A^3 := by
    have hb := Nat.mul_le_mul (show k-1 ≤ A by omega) (show p ≤ A by omega)
    change (k-1)*p+3 ≤ A^3
    rw [← pow_two] at hb
    omega
  have hsA : s+1 ≤ A^3 := by
    have h := Nat.le_self_pow (by decide : 4 ≠ 0) s
    have h' := Nat.le_self_pow (by decide : 3 ≠ 0) A
    omega
  have hbase : A^3 ≤ 2^(120*u) := by
    calc A^3 = (u+1)^120 := by dsimp [A]; rw [← pow_mul]
      _ ≤ (2^u)^120 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
      _ = 2^(120*u) := by rw [← pow_mul, Nat.mul_comm u 120]
  calc (s+1)*N^(g+2) ≤ 2^(120*u)*(2^(120*u))^(g+2) :=
        Nat.mul_le_mul (hsA.trans hbase) (Nat.pow_le_pow_left (hN.trans hbase) _)
    _ = 2^(120*u*(g+3)) := by rw [← pow_succ', ← pow_mul]
    _ < 2^s := Nat.pow_lt_pow_right (by decide) he

theorem eventually_variable_growth : ∀ᶠ k : ℕ in atTop,
    ∀ p g : ℕ, p+g=k → 1 ≤ g → g^5 ≤ k →
      let s := Nat.nthRoot 4 k
      let N := (k-1)*p+3
      3 < p ∧ g < p ∧ 0 < s ∧ s < p ∧ g*s ≤ p ∧ N^(g+2) < Nat.lcmUpto s := by
  filter_upwards [eventually_ge_atTop (40000^40 : ℕ)] with k hk
  exact fun _ _ => variable_growth_at hk

end E142MRST

end

-- LinearDeficit
section

/- Uniform multiplicity bounds for the intermediate gap deficits. -/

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

end

-- FixedCount
section

/- Counting short, equal and long gaps relative to the previous prime. -/

namespace E142FixedSqrt

theorem fixed_deficit_count {k q u x L D M : ℕ} (g : ℕ → ℕ) (hk : 5 ≤ k)
    (hq : q ≤ k) (hpos : 1 ≤ q) (hg : ∀ i ∈ Finset.range (k-2), g i ≤ k)
    (hL : ((Finset.range (k-2)).filter (fun i => k-q < g i)).card ≤ L)
    (hx : ((Finset.range (k-2)).filter (fun i => g i = k-q)).card + x ≤ k-1)
    (hm : ∀ s : ℕ, q+1 ≤ s → s ≤ u →
      ((Finset.range (k-2)).filter (fun i => g i = k-s)).card ≤ M)
    (hD : ∑ i ∈ Finset.range (k-2), (k-g i) ≤ D) :
    x ≤ 1+L+M*u+D/(u+1) := by
  let I := Finset.range (k-2)
  let high := I.filter (fun i => k-q < g i)
  let eq := I.filter (fun i => g i = k-q)
  let mid := I.filter (fun i => q+1 ≤ k-g i ∧ k-g i ≤ u)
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
    mid.card = ∑ s ∈ Finset.Icc (q+1) u, (mid.filter (fun i => k-g i = s)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro i hi
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2
    _ ≤ ∑ _s ∈ Finset.Icc (q+1) u, M := by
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

end E142FixedSqrt

end

-- squarearith
section

/-
# A square-root estimate for mixed progression covers

For a composite length `k ≥ 169`, suppose that an offset `x` satisfies
`x ≤ 3*minFac(k)+3+6u+⌊3k/(u+1)⌋` for every `3 ≤ u ≤ (k−3)/2`.
Taking `u = ⌊√k⌋` gives `x ≤ 12⌊√k⌋+5`. The first excluded offset is
at most `k−2` and at most `13√k`. The covering estimate is a hypothesis
of these arithmetic lemmas.
-/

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

end

-- FixedSqrtArith
section

/- Arithmetic for a fixed prime gap. -/
namespace E142FixedSqrt
open Filter Asymptotics

def fixedEnvelope (g k : ℕ) : ℕ := (6*g+6)*(k.sqrt+1)

theorem fixed_trial {g k : ℕ} (hk : (8*(g+1))^2 ≤ k) :
    fixedEnvelope g k + 1 ≤ k-g ∧ g+1 ≤ k.sqrt ∧ 2*k.sqrt ≤ k-1 ∧ k-g ≤ 2*(k-k.sqrt) := by
  let t := k.sqrt
  have ht : 8*(g+1) ≤ t := Nat.le_sqrt.mpr (by simpa only [pow_two] using hk)
  have hsq : t*t ≤ k := Nat.sqrt_le k
  have ht7 : 7 ≤ t := by omega
  have hB := Nat.mul_le_mul_right t ht
  have hC := Nat.mul_le_mul_left (g+1) ht7
  have hdom : (6*g+6)*(t+1)+1+g ≤ k := by nlinarith
  have hsmall : 2*t+1 ≤ k := by nlinarith
  change (6*g+6)*(t+1)+1 ≤ k-g ∧ g+1 ≤ t ∧ 2*t ≤ k-1 ∧ k-g ≤ 2*(k-t)
  omega

theorem fixed_bound_of_certificate {x g k : ℕ}
    (h : x ≤ 1 + (g+1)*k.sqrt + g + 3*g*k.sqrt + ((g+1)*k)/(k.sqrt+1)) :
    x ≤ fixedEnvelope g k := by
  have hs := Nat.lt_succ_sqrt k
  have hd : ((g+1)*k)/(k.sqrt+1) < (g+1)*(k.sqrt+1) := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left hs (Nat.succ_pos g)
  unfold fixedEnvelope
  nlinarith

theorem fixed_sqrt_asymptotics {F : Filter ℕ} (hF : F ≤ atTop) (g : ℕ) (E : ℕ → ℕ)
    (hE : ∀ᶠ k in F, E k ≤ fixedEnvelope g k + 1) :
    ((fun k : ℕ => (E k : ℝ)) =O[F] (fun k : ℕ => (k:ℝ)^(1/2:ℝ))) ∧
      ((fun k : ℕ => (E k : ℝ)) =o[F] (fun k : ℕ => (k:ℝ))) := by
  have hO : (fun k : ℕ => (E k : ℝ)) =O[F] (fun k : ℕ => (k:ℝ)^(1/2:ℝ)) := by
    apply isBigO_iff.mpr
    refine ⟨((12*g+13 : ℕ) : ℝ), ?_⟩
    filter_upwards [hE, hF (eventually_ge_atTop 1)] with k h hk
    have ht : 1 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
    have hC := Nat.mul_le_mul_left (6*g+6) ht
    have he : E k ≤ (12*g+13)*k.sqrt := by unfold fixedEnvelope at h; nlinarith
    have hr : (E k : ℝ) ≤ ((12*g+13 : ℕ):ℝ)*(k.sqrt : ℝ) := by exact_mod_cast he
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using
      hr.trans (mul_le_mul_of_nonneg_left (E142Sublinear.sqrt_natCast_le_rpow k) (Nat.cast_nonneg _))
  exact ⟨hO, hO.trans_isLittleO (E142Sublinear.sqrt_rpow_isLittleO_id.mono hF)⟩

end E142FixedSqrt

end

-- blocks
section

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

end

-- PrimeGap
section

/- # Prime and composite gaps in covers with a bounded surplus of holes -/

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

end

-- LocalOccupancy
section

/- # Occupancy and residue classes in consecutive blocks of a progression cover -/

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

end

-- OccupancyAudit
section

/- Arbitrary-surplus window audit. -/
namespace E142FixedGap
private theorem split_window_card (B : Finset ℕ) (k t a b : ℕ) :
    (E142Sublinear.W B k t (a+b)).card = (E142Sublinear.W B k t a).card + (E142Sublinear.W B k (t+a) b).card := by
  have hlow : t*k ≤ (t+a)*k := Nat.mul_le_mul_right k (by omega)
  have hhigh : (t+a)*k ≤ (t+a+b)*k := Nat.mul_le_mul_right k (by omega)
  have heq : E142Sublinear.W B k t (a+b) = E142Sublinear.W B k t a ∪ E142Sublinear.W B k (t+a) b := by
    ext x
    by_cases hx : x ∈ B
    · simp only [E142Sublinear.W, Finset.mem_filter, Finset.mem_union, hx, true_and, ← Nat.add_assoc]
      by_cases hmid : x ≤ (t+a)*k <;> omega
    · simp [E142Sublinear.W, hx]
  have hdisj : Disjoint (E142Sublinear.W B k t a) (E142Sublinear.W B k (t+a) b) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Nat.not_lt_of_ge (Finset.mem_filter.mp h1).2.2) (Finset.mem_filter.mp h2).2.1
  rw [heq, Finset.card_union_of_disjoint hdisj]

theorem window_occupancy {B : Finset ℕ} {k N L t d s : ℕ} (hk : 0 < k)
    (hN : L*k ≤ N) (hB : B.card ≤ L+s) (hc : E142Sublinear.Hits k N B) (ht : t+d ≤ L) :
    (E142Sublinear.W B k t d).card ≤ d+s ∧ d ≤ ((E142Sublinear.W B k t d).image (fun x => x%d)).card := by
  have lower (u e : ℕ) (hu : u+e ≤ L) : e ≤ (E142Sublinear.W B k u e).card :=
    (E142Sublinear.window_residue_card hk hc ((Nat.mul_le_mul_right k hu).trans hN)).trans Finset.card_image_le
  refine ⟨?_, E142Sublinear.window_residue_card hk hc ((Nat.mul_le_mul_right k ht).trans hN)⟩
  let e := L-(t+d)
  have he : t+d+e = L := by dsimp [e]; omega
  have hleft := lower 0 t (by omega)
  have hright := lower (t+d) e (by omega)
  have hsum : (E142Sublinear.W B k 0 (t+d+e)).card ≤ L+s :=
    (Finset.card_le_card (Finset.filter_subset _ B)).trans hB
  rw [split_window_card B k 0 (t+d) e, split_window_card B k 0 t d] at hsum
  simp only [Nat.zero_add] at hsum
  omega
end E142FixedGap

end

-- PairResidue
section

/- # Pairs at a fixed distance and occupied residue classes -/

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

end

-- Cap
section

/- Two-window pair counts with an arbitrary hole surplus. -/
namespace E142FixedSqrt
open E142Sublinear

private theorem fixed_tail_counts {B : Finset ℕ} {k N L s : ℕ} (hk : 0 < k)
    (hN : L*k ≤ N) (hB : B.card ≤ L+s) (hc : Hits k N B) :
    (B.filter (fun x => L*k<x)).card ≤ s := by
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
  change T.card ≤ s
  omega

theorem two_window_pair_capacity {B : Finset ℕ} {k N L d s : ℕ}
    (hk : 0 < k) (hd : 0 < d) (hdL : d ≤ L) (hdk : d ≤ k) (hov : L+1 ≤ 2*d)
    (hN : L*k ≤ N) (hsub : B ⊆ Finset.Icc 1 N) (hcard : B.card ≤ L+s)
    (H : Hits k N B) : (B.filter (fun x => x+d ∈ B)).card ≤ 3*s := by
  let U := W B k 0 d
  let V := W B k (L-d) d
  let pairs (S : Finset ℕ) := S.filter (fun x => x+d ∈ S)
  let late := (pairs B).filter (fun x => L*k < x+d)
  have bound (t : ℕ) (ht : t+d ≤ L) : (pairs (W B k t d)).card ≤ s := by
    obtain ⟨hsize,hres⟩ := E142FixedGap.window_occupancy hk hN hcard H ht
    have hc := pair_card_add_residue_card_le (W B k t d) hd
    dsimp [pairs]
    omega
  have hU : (pairs U).card ≤ s := bound 0 (by omega)
  have hV : (pairs V).card ≤ s := bound (L-d) (by omega)
  have htail : late.card ≤ s := by
    apply le_trans ?_ (fixed_tail_counts hk hN hcard H)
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
  change (pairs B).card ≤ 3*s
  omega
end E142FixedSqrt

end

-- GapBudget
section

/- # A bound on the sum of deficits between consecutive holes -/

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

end

-- ResidueRepeat
section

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

end

-- GapCapacityCore
section

/- # Repeated gap sizes and the occupied residue classes -/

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

end

-- GapCapacity
section

/- # Capacity bounds on exact consecutive gap sizes in a progression cover -/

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

end

-- DeficitCount
section

/- Counting gaps in four classes according to their deficit from `k`. -/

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

end

-- AnalyticGap
section

/- # Quantitative bound from consecutive holes in a finite progression cover -/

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

end

-- localcapsqrt
section

/- # Uniform capacity in two overlapping windows of complete blocks -/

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

end

-- VariableGapCount
section

/- Counting all gaps different from the previous prime on the conjectured endpoint board. -/

namespace E142VariableSeed

open E142Sublinear E142FixedSqrt

theorem exceptional_gap_bound {k p g : ℕ} (hk : 16 ≤ k) (hp : p.Prime)
    (hpg : p+g=k) (hg : 1 ≤ g) (hlargest : ∀ r : ℕ, r.Prime → r ≤ k → r ≤ p)
    {B : Finset ℕ} (hb : B ⊆ Finset.Icc 1 ((k-1)*p+3)) (hc : B.card=k-1)
    (hit : Hits k ((k-1)*p+3) B) :
    ((Finset.range (k-2)).filter (fun i => gap B i ≠ p)).card+1 ≤ 6*(g+1)*(k.sqrt+1) := by
  have hp₂ := hp.two_le
  have hkprod : (k-1)*p+p = k*p := by rw [← Nat.succ_mul,show (k-1).succ=k by omega]
  have hpprod : (p-1)*k+k = k*p := by rw [← Nat.succ_mul,show (p-1).succ=p by omega,Nat.mul_comm]
  have hN : (p-1)*k ≤ (k-1)*p+3 := by omega
  have h1 := Nat.mul_le_mul_right k (show 1 ≤ p-1 by omega)
  rw [Nat.one_mul] at h1
  have hsum := gapDeficit_budget_add (by omega : 5 ≤ k) hb hc hit (by omega)
  have hbudget : (p-1)*k + (g+1)*k = k*k := by rw [← Nat.add_mul, show p-1+(g+1)=k by omega]
  have hhigh := E142PrimeGap.previous_prime_gap_count hp (by omega) hlargest hN B hb hc hit
  have hcounts := (Finset.card_filter_add_card_filter_not (s:=Finset.range (k-2))
    (fun i => gap B i=p)).trans (Finset.card_range _)
  let E := ((Finset.range (k-2)).filter (fun i => gap B i ≠ p)).card
  have ht : 4 ≤ k.sqrt := Nat.le_sqrt.mpr hk
  have hu := Nat.sqrt_le k
  have hum := Nat.mul_le_mul_right k.sqrt ht
  have hu2 : 2*k.sqrt ≤ k-1 := by omega
  have bound : E+1 ≤ 1+((g+1)*k.sqrt+g)+(3*g)*k.sqrt+((g+1)*k)/(k.sqrt+1) := by
    apply fixed_deficit_count (gap B) (by omega : 5 ≤ k) (by omega : g ≤ k) hg
    · intro i hi
      have := Finset.mem_range.mp hi
      exact gap_le_of_hits (by omega) hb hit (by omega)
    · simpa only [show k-g=p by omega,show k-p=g by omega] using hhigh
    · dsimp [E]
      rw [show k-g=p by omega]
      omega
    · intro z hz hzu
      have hd : 0 < k-z := by omega
      have he := gap_card_le_pair_card B hd
      rw [hc,show k-1-1=k-2 by omega] at he
      exact he.trans (E142FixedSqrt.two_window_pair_capacity (by omega) hd (by omega : k-z ≤ p-1)
        (by omega) (by omega) hN hb (by omega : B.card ≤ p-1+g) hit)
    · omega
  have h := fixed_bound_of_certificate (g:=g) (k:=k) (x:=E+1) (by simpa only [Nat.add_assoc] using bound)
  simpa only [fixedEnvelope, Nat.mul_add, Nat.mul_one] using h

end E142VariableSeed

end

-- SeedScale
section

/- An explicit scale threshold for a seed of fourth-root length. -/

namespace E142PrimeGap

open Filter

theorem twentieth_root_bounds {k g : ℕ} (hg : g^5 ≤ k) :
    g+1 ≤ (Nat.nthRoot 20 k + 1)^4 ∧
    Nat.sqrt k + 1 ≤ (Nat.nthRoot 20 k + 1)^10 ∧
    Nat.nthRoot 4 k ≤ (Nat.nthRoot 20 k + 1)^5 := by
  let q := Nat.nthRoot 20 k
  have htop : k < (q+1)^20 := Nat.lt_pow_nthRoot_add_one (by decide) k
  have h₁ : g < (q+1)^4 := by
    apply lt_of_pow_lt_pow_left' 5
    rw [← pow_mul]
    exact hg.trans_lt htop
  have h₂ : Nat.sqrt k < (q+1)^10 := by
    apply lt_of_pow_lt_pow_left' 2
    rw [← pow_mul]
    exact (Nat.sqrt_le' k).trans_lt htop
  have h₃ : Nat.nthRoot 4 k < (q+1)^5 := by
    apply (Nat.nthRoot_lt_iff (by decide)).mpr
    rw [← pow_mul]
    exact htop
  exact ⟨h₁, h₂, h₃.le⟩

theorem seed_scale_of_le {C k g : ℕ} (hk : ((C+1)*2^19+2)^20 ≤ k) (hg : g^5 ≤ k) :
    (C*(g+1)*(Nat.sqrt k+1)+1)*Nat.nthRoot 4 k ≤ k-2 := by
  let q := Nat.nthRoot 20 k
  have hq : (C+1)*2^19+2 ≤ q := (Nat.le_nthRoot_iff (by decide)).mpr hk
  have hlo : q^20 ≤ k := Nat.pow_nthRoot_le (.inl (by decide))
  obtain ⟨hg', hu, hs⟩ := twentieth_root_bounds hg
  change g+1 ≤ (q+1)^4 at hg'
  change Nat.sqrt k+1 ≤ (q+1)^10 at hu
  change Nat.nthRoot 4 k ≤ (q+1)^5 at hs
  have hpos : 0 < q := by omega
  have hp : 1 ≤ (q+1)^14 := pow_pos (Nat.succ_pos q) _
  have hbound : (C*(g+1)*(Nat.sqrt k+1)+1)*Nat.nthRoot 4 k + 2 ≤ q^20 := calc
    _ ≤ (C*(q+1)^4*(q+1)^10+(q+1)^14)*(q+1)^5 + 2 := by gcongr
    _ = (C+1)*(q+1)^19+2 := by ring
    _ ≤ (C+1)*(2*q)^19+2 := by gcongr; omega
    _ = (C+1)*2^19*q^19+2 := by rw [mul_pow]; ring
    _ ≤ ((C+1)*2^19+2)*q^19 := by
      have hp' : 1 ≤ q^19 := pow_pos hpos _
      rw [Nat.add_mul ((C+1)*2^19) 2 (q^19)]
      exact Nat.add_le_add_left (by omega) _
    _ ≤ q*q^19 := Nat.mul_le_mul_right _ hq
    _ = q^20 := by ring
  omega

theorem seed_scale (C : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ g : ℕ, g^5 ≤ k →
    (C*(g+1)*(Nat.sqrt k+1)+1)*Nat.nthRoot 4 k ≤ k-2 := by
  filter_upwards [eventually_ge_atTop (((C+1)*2^19+2)^20)] with k hk
  exact fun _ hg => seed_scale_of_le hk hg

end E142PrimeGap

end

-- UniformBase
section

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

end

-- UniformGap
section

/- # A uniform bound on the largest gaps in covers of a long interval -/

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

end

-- StabilityCount
section

/- Exception counts and long constant runs in the ordered gaps of an odd-composite cover. -/

namespace E142RunRigidity

open E142Sublinear

/-- Every internal gap except those of the single distinguished size contributes to the
    deficit count. The estimate depends only on `k` and the chosen cutoff. -/
theorem exceptional_gap_count {k N u : ℕ} (hk : 9 ≤ k) (ho : k%2=1)
    (hn : ¬ k.Prime) (hu : 3 ≤ u) (hut : 2*u ≤ k-3) (hN : (k-3)*k ≤ N)
    (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 N) (hc : B.card=k-1) (H : Hits k N B) :
    ((Finset.range (k-2)).filter (fun i => gap B i ≠ k-2)).card ≤ 12+6*u+3*k/(u+1) := by
  let I := Finset.range (k-2)
  let exceptional := I.filter (fun i => gap B i ≠ k-2)
  have part : (I.filter (fun i => gap B i = k-2)).card + exceptional.card = k-2 :=
    (Finset.card_filter_add_card_filter_not (s := I) (fun i => gap B i = k-2)).trans
      (Finset.card_range _)
  have h := deficit_count_bound_linear (M := 6) (D := 3*k) (L := 12)
    (x := exceptional.card+1) (gap B) (by omega) hu (by omega) ?_
    (E142Uniform.uniform_large_gap_count hk ho hn hN B hB hc H) ?_ ?_
    (gapDeficit_budget (by omega) hB hc H hN)
  · change exceptional.card ≤ _
    omega
  · intro i hi
    have := Finset.mem_range.mp hi
    exact gap_le_of_hits (by omega) hB H (by omega)
  · change (I.filter (fun i => gap B i = k-2)).card + (exceptional.card+1) ≤ k-1
    omega
  · intro s hs hsu
    have hs0 : 0 < k-s := by omega
    have hcount := (gap_card_le_pair_card B hs0).trans (two_window_pair_capacity
      (by omega : 0 < k) hs0 (by omega : k-s ≤ k-3) (by omega) (by omega) hN hB (by omega) H)
    rwa [hc, show k-1-1=k-2 by omega] at hcount

/-- A run start indexes a hole followed by `R` consecutive nonexceptional gaps. -/
def NormalStart (bad : Finset ℕ) (n R i : ℕ) : Prop :=
  i+R ≤ n ∧ ∀ j ∈ Finset.Ico i (i+R), j ∉ bad

/-- Among the `n+1` hole indices bordering `n` gaps, at most `(bad.card+1)*R`
    fail to start such a run. Each failing index lies fewer than `R` places before
    an exceptional gap or before the terminal index `n`. -/
theorem nonstart_card_le (bad : Finset ℕ) (n R : ℕ) :
    (open scoped Classical in ((Finset.range (n+1)).filter (fun i => ¬ NormalStart bad n R i)).card)
      ≤ (bad.card+1)*R := by
  classical
  let near (t : ℕ) := (Finset.range R).image (fun j => t-j)
  have covers : ((Finset.range (n+1)).filter (fun i => ¬ NormalStart bad n R i)) ⊆
      (insert n bad).biUnion near := by
    intro i hi
    obtain ⟨hshort,hfail⟩ := Finset.mem_filter.mp hi
    have hin := Finset.mem_range.mp hshort
    by_cases hfit : i+R ≤ n
    · have hit : ∃ j ∈ Finset.Ico i (i+R), j ∈ bad := by
        by_contra! nohit
        exact hfail ⟨hfit, nohit⟩
      obtain ⟨j,hj,hbad⟩ := hit
      obtain ⟨hij,hji⟩ := Finset.mem_Ico.mp hj
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_of_mem hbad,
        Finset.mem_image.mpr ⟨j-i, Finset.mem_range.mpr (by omega), by omega⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_insert_self _ _,
        Finset.mem_image.mpr ⟨n-i, Finset.mem_range.mpr (by omega), by omega⟩⟩
  calc
    _ ≤ ((insert n bad).biUnion near).card := Finset.card_le_card covers
    _ ≤ ∑ t ∈ insert n bad, (near t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ insert n bad, R := Finset.sum_le_sum (fun _ _ =>
      (Finset.card_image_le).trans (Finset.card_range R).le)
    _ ≤ _ := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right R (Finset.card_insert_le _ _)

/-- A long enough sequence contains `R` consecutive nonexceptional gaps. -/
theorem exists_normal_start (bad : Finset ℕ) {n R : ℕ} (hlong : (bad.card+1)*R ≤ n) :
    ∃ i ≤ n, NormalStart bad n R i := by
  classical
  by_contra! h
  have he : (Finset.range (n+1)).filter (fun i => ¬ NormalStart bad n R i) = Finset.range (n+1) := by
    apply Finset.filter_eq_self.mpr
    intro i hi
    exact h i (by have := Finset.mem_range.mp hi; omega)
  have hb := nonstart_card_le bad n R
  rw [he, Finset.card_range] at hb
  omega

end E142RunRigidity

end

-- VariableSeed
section

/-
# A fourth-root run at the previous-prime spacing

Let `p` be the largest prime at most composite `k` and put `g=k-p`. Once
`k` is sufficiently large and `g^5 ≤ k`, any progression-hitting set of
`k-1` marks on `[1,(k-1)p+3]` has consecutive marks at `p`-spacing in
a run of more than `⌊k^(1/4)⌋` marks. The seed can be used in the extension
of @hrishikeshio's interior-point argument from team note #185028.
-/

namespace E142VariableSeed

open E142Sublinear E142RunRigidity Filter

/-- In the increasing enumeration of the actual cover, an entire run consists of p-steps. -/
theorem sorted_seed {k p g : ℕ} (hk : (7*2^19+2)^20 ≤ k) (hg5 : g^5 ≤ k)
    (hp : p.Prime) (hpg : p+g=k) (hg : 1 ≤ g) (hlargest : ∀ r : ℕ, r.Prime → r ≤ k → r ≤ p)
    {H : Finset ℕ} (hb : H ⊆ Finset.Icc 1 ((k-1)*p+3)) (hc : H.card=k-1)
    (hit : Hits k ((k-1)*p+3) H) :
    ∃ i : ℕ, i+Nat.nthRoot 4 k ≤ k-2 ∧
      ∀ j ≤ Nat.nthRoot 4 k, point H (i+j) = point H i+j*p := by
  have hk16 : 16 ≤ k := (by norm_num : 16 ≤ (7*2^19+2)^20).trans hk
  let bad := (Finset.range (k-2)).filter (fun i => gap H i ≠ p)
  have he : bad.card+1 ≤ 6*(g+1)*(k.sqrt+1) := exceptional_gap_bound hk16 hp hpg hg hlargest hb hc hit
  have hs := E142PrimeGap.seed_scale_of_le (C:=6) hk hg5
  have hspan := (Nat.mul_le_mul_right (Nat.nthRoot 4 k)
    (show bad.card+1 ≤ 6*(g+1)*(Nat.sqrt k+1)+1 by omega)).trans hs
  obtain ⟨i,_,hfit,hstart⟩ := exists_normal_start bad hspan
  refine ⟨i,hfit,?_⟩
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hnon := hstart (i+j) (Finset.mem_Ico.mpr (by omega))
    have hstep : gap H (i+j) = p := by
      by_contra hn
      exact hnon (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩)
    unfold gap at hstep
    have hlt := point_strict (B:=H) (i:=i+j) (j:=i+j+1) (by omega) (by omega)
    have hprev := ih (by omega)
    rw [Nat.succ_mul,show i+(j+1)=i+j+1 by omega]
    omega

/-- Seed interface on the genuine point set. -/
theorem exists_seed {k p g : ℕ} (hk : (7*2^19+2)^20 ≤ k) (hg5 : g^5 ≤ k)
    (hp : p.Prime) (hpg : p+g=k) (hg : 1 ≤ g) (hlargest : ∀ r : ℕ, r.Prime → r ≤ k → r ≤ p)
    {H : Finset ℕ} (hb : H ⊆ Finset.Icc 1 ((k-1)*p+3)) (hc : H.card=k-1)
    (hit : Hits k ((k-1)*p+3) H) : ∃ a : ℕ, ∀ j < Nat.nthRoot 4 k, a+j*p ∈ H := by
  have hk16 : 16 ≤ k := (by norm_num : 16 ≤ (7*2^19+2)^20).trans hk
  obtain ⟨i,hi,hpoint⟩ := sorted_seed hk hg5 hp hpg hg hlargest hb hc hit
  refine ⟨point H i,?_⟩
  intro j hj
  rw [← hpoint j hj.le]
  exact point_mem (by omega)

theorem eventually_seed : ∀ᶠ k : ℕ in atTop, ∀ p g : ℕ, g^5 ≤ k → p.Prime →
    p+g=k → 1 ≤ g → (∀ r : ℕ, r.Prime → r ≤ k → r ≤ p) →
    ∀ H : Finset ℕ, H ⊆ Finset.Icc 1 ((k-1)*p+3) → H.card=k-1 →
      Hits k ((k-1)*p+3) H → ∃ a : ℕ, ∀ j < Nat.nthRoot 4 k, a+j*p ∈ H := by
  filter_upwards [eventually_ge_atTop ((7*2^19+2)^20)] with k hk
  exact fun _ _ hg5 hp hpg hg hl _ hb hc hit => exists_seed hk hg5 hp hpg hg hl hb hc hit

end E142VariableSeed

end

-- VariableExact
section

/- Exact diagonal mixed van der Waerden numbers when the gap to the preceding prime is small. -/

namespace E142MRST
open E142Sublinear Filter

theorem variable_gap_exact {k p g : ℕ} (hk : 40000^40 ≤ k)
    (hp : p.Prime) (hpg : p+g=k) (hg : 1 ≤ g) (hg5 : g^5 ≤ k)
    (hmax : ∀ r : ℕ, r.Prime → r ≤ k → r ≤ p) :
    w2Diagonal k = (k-1)*p+3 := by
  have hseedcut : (7*2^19+2)^20 ≤ k :=
    (by norm_num : (7*2^19+2)^20 ≤ (40000:ℕ)^40).trans hk
  obtain ⟨hp4,hgp,hs,hsp,hgs,hlarge⟩ := variable_growth_at hk hpg hg hg5
  subst k
  exact w2_eq_of_general_seed hp hp4 hg hgp hs hsp hgs rfl hlarge
    (fun _ hb hc hit => E142VariableSeed.exists_seed hseedcut hg5 hp rfl hg hmax hb hc hit)

theorem eventually_variable_gap_exact :
    ∀ᶠ k : ℕ in atTop, ∀ p g : ℕ, p.Prime → p+g=k → 1 ≤ g →
      g^5 ≤ k → (∀ r : ℕ, r.Prime → r ≤ k → r ≤ p) →
      w2Diagonal k = (k-1)*p+3 := by
  filter_upwards [eventually_ge_atTop (40000^40)] with k hk
  exact fun _ _ hp hpg hg hg5 hmax => variable_gap_exact hk hp hpg hg hg5 hmax

end E142MRST

end

#print axioms E142MRST.variable_gap_exact
#print axioms E142MRST.eventually_variable_gap_exact
