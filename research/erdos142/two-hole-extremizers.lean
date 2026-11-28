import FormalConjectures.ErdosProblems.«142»

/-!
# Maximum progression-free subsets of a short interval

For `3 ≤ k` and `2*k ≤ N ≤ 3*k-3`, the maximum size is `N-2`.
Every extremizer omits two points, one of each parity. The unit-step progressions
impose three gap inequalities. For the step-two progressions both points must
lie in the overlap of the admissible windows of their own parity.
Writing the missing integers as `k-i` and `2*k-j`, with `t = 3*k-N`,
this gives `0 ≤ i ≤ j < t`. The offsets have opposite parity for even `k`
and equal parity for odd `k`. The number of optimal subsets is thus
`(⌊t/2⌋ + k%2) * ⌈t/2⌉`, including the endpoints of the strip.

At `N = 3*k-2`, the extra progression of difference three changes the answer.
There are two pairs of omissions for k congruent to 1 or 5 modulo 6, one pair
for residue 4, and none for residues 0, 2 or 3. If no pair suffices, the maximum
size is N-3. The boundary argument includes k=3.

Landman, Robertson and Culver, *Some New Exact van der Waerden Numbers*, Integers
5(2) (2005), A10, Section 3 (https://arxiv.org/abs/math/0507019), treat the
mixed van der Waerden numbers: the two-color case gives the parity threshold
around 2k-1, and the three-color result implies the finite-strip value for k>3.
Left to Solve, Erdős 142 team note #174474
(https://lefttosolve.com/p/Erdos142.erdos_142.variants.isTheta), discusses a periodic-deletion
construction that also gives the value on this strip when k is odd.
The classification below describes all optimal subsets for both parities.
-/

namespace E142Finite

/-- A progression-free set misses a point in every block of `k` consecutive integers. -/
theorem misses_block {s : Finset ℕ} {k : ℕ} (hk : 1 < k)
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

/-- Two disjoint consecutive blocks force at least two omissions. -/
theorem strip_upper {k N : ℕ} (hk : 3 ≤ k) (hN : 2*k ≤ N) :
    Erdos142.r k N ≤ N-2 := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨s, hs, hfree, rfl⟩
  obtain ⟨x, hxlo, hxhi, hx⟩ := misses_block (by omega : 1 < k) hfree 1
  obtain ⟨y, hylo, hyhi, hy⟩ := misses_block (by omega : 1 < k) hfree (1+k)
  have hx' : x ∈ Finset.Icc 1 N \ s :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hxlo, by omega⟩, hx⟩
  have hy' : y ∈ Finset.Icc 1 N \ s :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hy⟩
  have hc : 1 < (Finset.Icc 1 N \ s).card :=
    Finset.one_lt_card.mpr ⟨x, hx', y, hy', by omega⟩
  rw [Finset.card_sdiff_of_subset hs, Nat.card_Icc] at hc
  omega

end E142Finite

namespace E142Finite

/-- Every positive-step progression with k terms in [1,N] contains a or b. -/
def PairHits (k N a b : ℕ) : Prop :=
  ∀ s d : ℕ, 1 ≤ s → 1 ≤ d → s + (k-1)*d ≤ N →
    ∃ i : ℕ, i < k ∧ (s+i*d = a ∨ s+i*d = b)

lemma parity_window {s N k c : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (he : s+(k-1)*2 ≤ N) (hl : N < c+2*k) (hu : c ≤ 2*k) (hp : c%2 = s%2) :
    ∃ i : ℕ, i < k ∧ s+i*2 = c := by
  refine ⟨(c-s)/2, ?_, ?_⟩ <;> omega

lemma pair_hits_iff {k N a b : ℕ} (hk : 2 ≤ k) (hL : 2*k ≤ N) (hU : N ≤ 3*k-3)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ N) :
    PairHits k N a b ↔ a ≤ k ∧ b ≤ a+k ∧ N < b+k ∧
      a%2 ≠ b%2 ∧ N < a+2*k ∧ b ≤ 2*k := by
  constructor
  · intro H
    obtain ⟨i, hi, hi'⟩ := H 1 1 (by omega) (by omega) (by omega)
    have gap : b ≤ a+k := by
      by_contra! h
      obtain ⟨j, hj, hj'⟩ := H (a+1) 1 (by omega) (by omega) (by omega)
      omega
    have tailGap : N < b+k := by
      by_contra! h
      obtain ⟨j, hj, hj'⟩ := H (b+1) 1 (by omega) (by omega) (by omega)
      omega
    refine ⟨by omega, gap, tailGap, ?_⟩
    obtain ⟨u, hu, hu'⟩ := H 1 2 (by omega) (by omega) (by omega)
    obtain ⟨v, hv, hv'⟩ := H 2 2 (by omega) (by omega) (by omega)
    refine ⟨by omega, ?_, by omega⟩
    obtain ⟨w, hw, hw'⟩ := H (N+1-2*k) 2 (by omega) (by omega) (by omega)
    obtain ⟨z, hz, hz'⟩ := H (N+2-2*k) 2 (by omega) (by omega) (by omega)
    omega
  · rintro ⟨head, gap, tailGap, parity, lower, upper⟩ s d hs hd he
    have hd' : d ≤ 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left (k-1) h
      omega
    rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
    · by_cases h : s ≤ a
      · exact ⟨a-s, by omega, Or.inl (by omega)⟩
      · exact ⟨b-s, by omega, Or.inr (by omega)⟩
    · by_cases hp : a%2 = s%2
      · obtain ⟨i, hi, hx⟩ := parity_window hs (by omega) he lower (by omega) hp
        exact ⟨i, hi, Or.inl hx⟩
      · obtain ⟨i, hi, hx⟩ := parity_window hs (by omega) he (by omega : N < b+2*k) upper (by omega)
        exact ⟨i, hi, Or.inr hx⟩

lemma two_holes_free_iff_hits {k N a b : ℕ} (hk : 2 ≤ k) :
    ((((Finset.Icc 1 N).erase a).erase b : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ↔
      PairHits k N a b := by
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
    have hsub : (P : Set ℕ) ⊆ ((((Finset.Icc 1 N).erase a).erase b : Finset ℕ) : Set ℕ) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (show x ∈ P from hx)
      have hi' := Finset.mem_range.mp hi
      have := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
      exact Finset.mem_erase.mpr ⟨fun e => h ⟨i, hi', Or.inr e⟩,
        Finset.mem_erase.mpr ⟨fun e => h ⟨i, hi', Or.inl e⟩, Finset.mem_Icc.mpr (by omega)⟩⟩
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
    · have hm (i : ℕ) (hi : i < k) := Finset.mem_erase.mp (hsub (hmem i hi))
      have hbnd (i : ℕ) (hi : i < k) := Finset.mem_Icc.mp (Finset.mem_erase.mp (hm i hi).2).2
      obtain ⟨i, hi, hx⟩ := hits s d (by simpa using (hbnd 0 (by omega)).1)
        (by omega) (hbnd (k-1) (by omega)).2
      exact (hx.elim (Finset.mem_erase.mp (hm i hi).2).1 (hm i hi).1).elim

theorem two_holes_free_iff {k N a b : ℕ} (hk : 2 ≤ k) (hL : 2*k ≤ N)
    (hU : N ≤ 3*k-3) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ N) :
    ((((Finset.Icc 1 N).erase a).erase b : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ↔
      a ≤ k ∧ b ≤ a+k ∧ N < b+k ∧ a%2 ≠ b%2 ∧ N < a+2*k ∧ b ≤ 2*k :=
  (two_holes_free_iff_hits hk).trans (pair_hits_iff hk hL hU ha hab hb)

end E142Finite

namespace E142Finite

/-- A subset of the interval of cardinality `N - 2` omits exactly two points. -/
theorem card_sub_two_iff_erase_pair {N : ℕ} (hN : 2 ≤ N) (S : Finset ℕ) :
    S ⊆ Finset.Icc 1 N ∧ S.card = N - 2 ↔
      ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ N ∧ S = ((Finset.Icc 1 N).erase a).erase b := by
  let I := Finset.Icc 1 N
  have hI : I.card = N := by simp [I]
  constructor
  · rintro ⟨hs, hc⟩
    change S ⊆ I at hs
    have hD : (I \ S).card = 2 := by rw [Finset.card_sdiff_of_subset hs, hI, hc]; omega
    obtain ⟨x, y, hne, hxy⟩ := Finset.card_eq_two.mp hD
    have pair : ∃ a b : ℕ, a < b ∧ I \ S = {a, b} := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨x, y, h, hxy⟩
      · exact ⟨y, x, h, hxy.trans (Finset.pair_comm x y)⟩
    obtain ⟨a, b, hab, hpair⟩ := pair
    have ha : a ∈ I \ S := by simp [hpair]
    have hb : b ∈ I \ S := by simp [hpair]
    refine ⟨a, b, (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1).1, hab,
      (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hb).1).2, ?_⟩
    calc
      S = I \ (I \ S) := (Finset.sdiff_sdiff_eq_self hs).symm
      _ = (I.erase a).erase b := by rw [hpair, Finset.pair_comm a b, Finset.sdiff_insert,
          Finset.sdiff_singleton_eq_erase]
  · rintro ⟨a, b, ha, hab, hb, rfl⟩
    have hma : a ∈ I := Finset.mem_Icc.mpr ⟨ha, by omega⟩
    have hmb : b ∈ I.erase a := Finset.mem_erase.mpr
      ⟨hab.ne', Finset.mem_Icc.mpr ⟨by omega, hb⟩⟩
    refine ⟨(Finset.erase_subset b _).trans (Finset.erase_subset a _), ?_⟩
    change ((I.erase a).erase b).card = N - 2
    rw [Finset.card_erase_of_mem hmb, Finset.card_erase_of_mem hma, hI]
    omega

end E142Finite

namespace E142Finite

/-- The odd integer at or immediately below `k`, paired with `2(k-1)`, is a witness. -/
theorem strip_lower {k N : ℕ} (hk : 3 ≤ k) (hL : 2*k ≤ N) (hU : N ≤ 3*k-3) :
    N-2 ≤ Erdos142.r k N := by
  let a := 2*((k-1)/2)+1
  let b := 2*(k-1)
  let S := ((Finset.Icc 1 N).erase a).erase b
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hab : a < b := by dsimp [a,b]; omega
  have hb : b ≤ N := by dsimp [b]; omega
  have hfree : (S : Set ℕ).IsAPOfLengthFree k :=
    (two_holes_free_iff (by omega) hL hU ha hab hb).mpr (by dsimp [a,b]; omega)
  have ⟨hsub,hcard⟩ := (card_sub_two_iff_erase_pair (by omega : 2 ≤ N) S).mpr
    ⟨a,b,ha,hab,hb,rfl⟩
  rw [← hcard]
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hsub, hfree, rfl⟩

end E142Finite

namespace E142Finite

/-- The extremal size on the interval between two and three disjoint blocks. -/
theorem strip_eq {k N : ℕ} (hk : 3 ≤ k) (hL : 2*k ≤ N) (hU : N ≤ 3*k-3) :
    Erdos142.r k N = N-2 :=
  (strip_upper hk hL).antisymm (strip_lower hk hL hU)

/-- The actual family of maximum-cardinality progression-free subsets of the interval. -/
noncomputable def extremalSets (k N : ℕ) : Finset (Finset ℕ) :=
  open scoped Classical in
  ((Finset.Icc 1 N).powersetCard (Erdos142.r k N)).filter
    (fun S => (S : Set ℕ).IsAPOfLengthFree k)

/-- Classification of every extremal set by its two omitted integers. -/
theorem mem_extremalSets_iff {k N : ℕ} (hk : 3 ≤ k) (hL : 2*k ≤ N)
    (hU : N ≤ 3*k-3) (S : Finset ℕ) :
    S ∈ extremalSets k N ↔ ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ N ∧
      (a ≤ k ∧ b ≤ a+k ∧ N < b+k ∧ a%2 ≠ b%2 ∧ N < a+2*k ∧ b ≤ 2*k) ∧
      S = ((Finset.Icc 1 N).erase a).erase b := by
  classical
  simp only [extremalSets, Finset.mem_filter, Finset.mem_powersetCard, strip_eq hk hL hU]
  rw [card_sub_two_iff_erase_pair (by omega)]
  constructor
  · rintro ⟨⟨a,b,ha,hab,hb,rfl⟩, hfree⟩
    exact ⟨a,b,ha,hab,hb,(two_holes_free_iff (by omega) hL hU ha hab hb).mp hfree,rfl⟩
  · rintro ⟨a,b,ha,hab,hb,hpair,rfl⟩
    exact ⟨⟨a,b,ha,hab,hb,rfl⟩,(two_holes_free_iff (by omega) hL hU ha hab hb).mpr hpair⟩

private theorem pair_injective {N a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ N)
    (hcd : c < d)
    (he : ((Finset.Icc 1 N).erase a).erase b = ((Finset.Icc 1 N).erase c).erase d) :
    (a,b) = (c,d) := by
  have hp (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      (x ≠ b ∧ x ≠ a) ↔ (x ≠ d ∧ x ≠ c) := by
    have hm : x ∈ ((Finset.Icc 1 N).erase a).erase b ↔
        x ∈ ((Finset.Icc 1 N).erase c).erase d := by rw [he]
    simpa only [Finset.mem_erase, hx, and_true] using hm
  have h1 := hp a (Finset.mem_Icc.mpr (by omega))
  have h2 := hp b (Finset.mem_Icc.mpr (by omega))
  apply Prod.ext <;> dsimp <;> omega

end E142Finite

namespace E142Finite

/-- Sorted offsets of the two missing points with the required parity difference. -/
def offsetPairs (k t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range t) ×ˢ (Finset.range t)).filter (fun p => p.1 ≤ p.2 ∧ (k+p.1)%2 ≠ p.2%2)

theorem mem_offsetPairs (k t i j : ℕ) :
    (i,j) ∈ offsetPairs k t ↔ i ≤ j ∧ j < t ∧ (k+i)%2 ≠ j%2 := by
  simp only [offsetPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem offsetPairs_step (k t : ℕ) :
    (offsetPairs k (t+2)).card = (offsetPairs k t).card + (t+1+k%2) := by
  let shift (p : ℕ × ℕ) : ℕ × ℕ := (p.1+2,p.2+2)
  let first (j : ℕ) : ℕ × ℕ := ((k+j+1)%2,j)
  let interval := Finset.Ico (1-k%2) (t+2)
  have decomp : offsetPairs k (t+2) = (offsetPairs k t).image shift ∪ interval.image first := by
    ext ⟨i,j⟩
    rw [mem_offsetPairs, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨hij,hj,hp⟩
      by_cases hi : 2 ≤ i
      · left
        refine ⟨(i-2,j-2),(mem_offsetPairs ..).mpr ⟨by omega,by omega,by omega⟩,?_⟩
        exact Prod.ext (by dsimp [shift]; omega) (by dsimp [shift]; omega)
      · right
        refine ⟨j,Finset.mem_Ico.mpr ⟨by omega,hj⟩,?_⟩
        exact Prod.ext (by dsimp [first]; omega) rfl
    · rintro (⟨⟨a,b⟩,hab,eq⟩ | ⟨r,hr,eq⟩)
      · obtain ⟨hle,hb,hp⟩ := (mem_offsetPairs ..).mp hab
        change (a+2,b+2) = (i,j) at eq
        cases eq
        omega
      · obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hr
        change ((k+r+1)%2,r) = (i,j) at eq
        cases eq
        omega
  have disj : Disjoint ((offsetPairs k t).image shift) (interval.image first) := by
    rw [Finset.disjoint_left]
    rintro _ hx hy
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hy
    have hf := congrArg Prod.fst hj
    change (k+j+1)%2 = a+2 at hf
    omega
  have hs : Function.Injective shift := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    change (a+2,b+2) = (c+2,d+2) at he
    simpa using he
  have hf : Function.Injective first := fun _ _ he => congrArg Prod.snd he
  rw [decomp, Finset.card_union_of_disjoint disj, Finset.card_image_of_injective _ hs,
    Finset.card_image_of_injective _ hf, Nat.card_Ico]
  omega

theorem offsetPairs_card (k t : ℕ) :
    (offsetPairs k t).card = (t/2 + k%2)*((t+1)/2) := by
  induction t using Nat.twoStepInduction with
  | zero => simp [offsetPairs]
  | one =>
    by_cases he : k%2=0
    · simp [offsetPairs, Finset.range_one, Finset.filter_singleton, he]
    · have ho : k%2=1 := by omega
      simp [offsetPairs, Finset.range_one, Finset.filter_singleton, ho]
  | more t ih _ =>
    rw [offsetPairs_step, ih, show (t+2)/2 = t/2+1 by omega,
      show (t+2+1)/2 = (t+1)/2+1 by omega]
    have ht : t + 1 + k%2 = (t/2+k%2) + (t+1)/2 + 1 := by omega
    rw [ht]
    ring

end E142Finite

namespace E142Finite

/-- Sorted missing positions satisfying the two-hole classifier in the short strip. -/
def holePairs (k N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter fun p =>
    1 ≤ p.1 ∧ p.1 < p.2 ∧ p.1 ≤ k ∧ p.2 ≤ p.1+k ∧ N < p.2+k ∧
      p.1%2 ≠ p.2%2 ∧ N < p.1+2*k ∧ p.2 ≤ 2*k

theorem mem_holePairs {k N a b : ℕ} :
    (a,b) ∈ holePairs k N ↔ 1 ≤ a ∧ a < b ∧ b ≤ N ∧
      (a ≤ k ∧ b ≤ a+k ∧ N < b+k ∧ a%2 ≠ b%2 ∧ N < a+2*k ∧ b ≤ 2*k) := by
  simp only [holePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Reflecting the two offsets in `k` and `2*k` recovers the missing positions. -/
theorem holePairs_eq_image {k N : ℕ} (hk : 3 ≤ k) (hL : 2*k ≤ N) (_hU : N ≤ 3*k-3) :
    holePairs k N = (offsetPairs k (3*k-N)).image (fun p => (k-p.1, 2*k-p.2)) := by
  ext ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨ha, hab, hb, hak, hgap, htail, hpar, hhead, hbk⟩ := mem_holePairs.mp h
    apply Finset.mem_image.mpr
    refine ⟨(k-a, 2*k-b), (mem_offsetPairs _ _ _ _).mpr ?_, ?_⟩
    · omega
    · apply Prod.ext <;> dsimp <;> omega
  · intro h
    obtain ⟨⟨i,j⟩, hmem, he⟩ := Finset.mem_image.mp h
    obtain ⟨hij, hj, hp⟩ := (mem_offsetPairs _ _ _ _).mp hmem
    change (k-i, 2*k-j) = (a,b) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact mem_holePairs.mpr (by omega)

theorem card_holePairs {k N : ℕ} (hk : 3 ≤ k) (hL : 2*k ≤ N) (hU : N ≤ 3*k-3) :
    (holePairs k N).card = (offsetPairs k (3*k-N)).card := by
  rw [holePairs_eq_image hk hL hU]
  apply Finset.card_image_of_injOn
  rintro ⟨i,j⟩ h ⟨i',j'⟩ h' he
  obtain ⟨hij, hj, -⟩ := (mem_offsetPairs _ _ _ _).mp h
  obtain ⟨hij', hj', -⟩ := (mem_offsetPairs _ _ _ _).mp h'
  obtain ⟨hi, hjj⟩ := Prod.mk.inj he
  apply Prod.ext <;> dsimp at * <;> omega

end E142Finite

namespace E142Finite

private theorem extremalSets_image {k N : ℕ} (hk : 3 ≤ k) (hL : 2*k ≤ N)
    (hU : N ≤ 3*k-3) : extremalSets k N = (holePairs k N).image
      (fun p => ((Finset.Icc 1 N).erase p.1).erase p.2) := by
  classical
  ext S
  rw [mem_extremalSets_iff hk hL hU, Finset.mem_image]
  constructor
  · rintro ⟨a,b,ha,hab,hb,hpair,rfl⟩
    exact ⟨(a,b),mem_holePairs.mpr ⟨ha,hab,hb,hpair⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,hp,rfl⟩
    obtain ⟨ha,hab,hb,hpair⟩ := mem_holePairs.mp hp
    exact ⟨a,b,ha,hab,hb,hpair,rfl⟩

/-- Classify the actual extremal sets by two ordered offsets and one parity condition. -/
theorem mem_extremalSets_iff_offsets {k N : ℕ} (hk : 3 ≤ k) (hL : 2*k ≤ N)
    (hU : N ≤ 3*k-3) (S : Finset ℕ) :
    S ∈ extremalSets k N ↔ ∃ i j : ℕ, i ≤ j ∧ j < 3*k-N ∧ (k+i)%2 ≠ j%2 ∧
      S = ((Finset.Icc 1 N).erase (k-i)).erase (2*k-j) := by
  rw [extremalSets_image hk hL hU, holePairs_eq_image hk hL hU, Finset.mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1,h2,h3⟩ := (mem_offsetPairs ..).mp hij
    exact ⟨i,j,h1,h2,h3,rfl⟩
  · rintro ⟨i,j,h1,h2,h3,rfl⟩
    exact ⟨(k-i,2*k-j), Finset.mem_image.mpr
      ⟨(i,j),(mem_offsetPairs ..).mpr ⟨h1,h2,h3⟩,rfl⟩,rfl⟩

/-- Count optimal subsets themselves via the unique sorted pair of missing points. -/
theorem card_extremalSets {k N : ℕ} (hk : 3 ≤ k) (hL : 2*k ≤ N) (hU : N ≤ 3*k-3) :
    (extremalSets k N).card =
      ((3*k-N)/2 + k%2)*((3*k-N+1)/2) := by
  rw [extremalSets_image hk hL hU, Finset.card_image_of_injOn, card_holePairs hk hL hU,
    offsetPairs_card]
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq h
  obtain ⟨ha,hab,hb,-⟩ := mem_holePairs.mp hp
  obtain ⟨-,hcd,-⟩ := mem_holePairs.mp hq
  exact pair_injective ha hab hb hcd h

end E142Finite


namespace E142Finite

/-- In addition to meeting the step-one and step-two progressions, the holes
must meet the single step-three progression, which begins at `1`. -/
theorem pair_hits_edge_iff {k a b : ℕ} (hk : 3 ≤ k)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 3*k-2) :
    PairHits k (3*k-2) a b ↔
      (k-1 ≤ a ∧ a ≤ k ∧ 2*k-1 ≤ b ∧ b ≤ 2*k ∧ b ≤ a+k) ∧
        a%2 ≠ b%2 ∧ (a%3 = 1 ∨ b%3 = 1) := by
  constructor
  · intro H
    have head : a ≤ k := by
      obtain ⟨i, hi, hx⟩ := H 1 1 (by omega) (by omega) (by omega)
      omega
    have gap : b ≤ a+k := by
      by_contra! h
      obtain ⟨i, hi, hx⟩ := H (a+1) 1 (by omega) (by omega) (by omega)
      omega
    have tail : 2*k-1 ≤ b := by
      obtain ⟨i, hi, hx⟩ := H (2*k-1) 1 (by omega) (by omega) (by omega)
      omega
    have first (s : ℕ) (hs : s = 1 ∨ s = 2) :=
      H s 2 (by omega) (by omega) (by omega)
    obtain ⟨i, hi, hx⟩ := first 1 (Or.inl rfl)
    obtain ⟨j, hj, hy⟩ := first 2 (Or.inr rfl)
    have parity : a%2 ≠ b%2 := by omega
    have upper : b ≤ 2*k := by omega
    have lower : k-1 ≤ a := by
      obtain ⟨u, hu, hu'⟩ := H (k-1) 2 (by omega) (by omega) (by omega)
      obtain ⟨v, hv, hv'⟩ := H k 2 (by omega) (by omega) (by omega)
      omega
    refine ⟨⟨lower, head, tail, upper, gap⟩, parity, ?_⟩
    obtain ⟨w, hw, hw'⟩ := H 1 3 (by omega) (by omega) (by omega)
    omega
  · rintro ⟨⟨al, au, bl, bu, gap⟩, parity, mod3⟩ s d hs hd he
    have hstep : d ≤ 3 := by
      by_contra! h
      have := Nat.mul_le_mul_left (k-1) h
      omega
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
    · by_cases h : s ≤ a
      · exact ⟨a-s, by omega, Or.inl (by omega)⟩
      · exact ⟨b-s, by omega, Or.inr (by omega)⟩
    · by_cases hp : a%2 = s%2
      · obtain ⟨i, hi, hx⟩ := parity_window hs (by omega) he (by omega : 3*k-2 < a+2*k)
          (by omega) hp
        exact ⟨i, hi, Or.inl hx⟩
      · obtain ⟨i, hi, hx⟩ := parity_window hs (by omega) he (by omega : 3*k-2 < b+2*k)
          bu (by omega)
        exact ⟨i, hi, Or.inr hx⟩
    · have hs' : s = 1 := by omega
      rcases mod3 with h | h
      · exact ⟨(a-1)/3, by omega, Or.inl (by omega)⟩
      · exact ⟨(b-1)/3, by omega, Or.inr (by omega)⟩

/-- The sorted pairs of omitted points whose complement is progression-free. -/
noncomputable def edgePairs (k : ℕ) : Finset (ℕ × ℕ) :=
  open scoped Classical in
  (((Finset.Icc 1 (3*k-2)) ×ˢ (Finset.Icc 1 (3*k-2))).filter
    (fun p => p.1 < p.2 ∧ PairHits k (3*k-2) p.1 p.2))

theorem mem_edgePairs {k a b : ℕ} :
    (a,b) ∈ edgePairs k ↔ 1 ≤ a ∧ a < b ∧ b ≤ 3*k-2 ∧ PairHits k (3*k-2) a b := by
  classical
  simp only [edgePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha,_⟩,⟨_,hb⟩⟩,hab,hH⟩
    exact ⟨ha,hab,hb,hH⟩
  · rintro ⟨ha,hab,hb,hH⟩
    exact ⟨⟨⟨ha,by omega⟩,⟨by omega,hb⟩⟩,hab,hH⟩

/-- Explicit holes for each residue class of `k` modulo six. -/
theorem edgePairs_eq {k : ℕ} (hk : 3 ≤ k) : edgePairs k =
    if k%6 = 1 ∨ k%6 = 5 then {(k,2*k), (k-1,2*k-1)}
    else if k%6 = 4 then {(k,2*k-1)} else ∅ := by
  classical
  ext ⟨a,b⟩
  rw [mem_edgePairs]
  have he : (1 ≤ a ∧ a < b ∧ b ≤ 3*k-2 ∧ PairHits k (3*k-2) a b) ↔
      (1 ≤ a ∧ a < b ∧ b ≤ 3*k-2) ∧
        (k-1 ≤ a ∧ a ≤ k ∧ 2*k-1 ≤ b ∧ b ≤ 2*k ∧ b ≤ a+k) ∧
        a%2 ≠ b%2 ∧ (a%3 = 1 ∨ b%3 = 1) := by
    constructor
    · rintro ⟨ha,hab,hb,H⟩
      exact ⟨⟨ha,hab,hb⟩, (pair_hits_edge_iff hk ha hab hb).mp H⟩
    · rintro ⟨⟨ha,hab,hb⟩,H⟩
      exact ⟨ha,hab,hb,(pair_hits_edge_iff hk ha hab hb).mpr H⟩
  rw [he]
  have cases_ab (H : k-1 ≤ a ∧ a ≤ k ∧ 2*k-1 ≤ b ∧ b ≤ 2*k ∧ b ≤ a+k) :
      (a = k ∧ b = 2*k) ∨ (a = k-1 ∧ b = 2*k-1) ∨ (a = k ∧ b = 2*k-1) := by omega
  have h2 : k%6%2 = k%2 := Nat.mod_mod_of_dvd _ (by decide)
  have h3 : k%6%3 = k%3 := Nat.mod_mod_of_dvd _ (by decide)
  have h6 := Nat.mod_lt k (by decide : 0 < 6)
  constructor
  · rintro ⟨_,H,hp,ht⟩
    rcases cases_ab H with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> subst a <;> subst b <;>
      interval_cases hr : k%6 <;> simp [hr, Prod.mk.injEq] at * <;> omega
  · intro h
    interval_cases hr : k%6 <;> simp [Prod.mk.injEq] at h h2 h3
    · rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] <;> omega
    · obtain ⟨ha,hb⟩ := h
      rw [ha,hb]
      omega
    · rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] <;> omega

theorem card_edgePairs {k : ℕ} (hk : 3 ≤ k) : (edgePairs k).card =
    if k%6 = 1 ∨ k%6 = 5 then 2 else if k%6 = 4 then 1 else 0 := by
  rw [edgePairs_eq hk]
  split <;> (try split)
  · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega)]
    rfl
  · rfl
  · rfl

end E142Finite


namespace E142Finite

/-- The progression-free subsets of `[1,N]` with two missing points. -/
noncomputable def twoHoleSets (k N : ℕ) : Finset (Finset ℕ) :=
  open scoped Classical in
  ((Finset.Icc 1 N).powersetCard (N-2)).filter (fun S => (S : Set ℕ).IsAPOfLengthFree k)

def omitPair (N : ℕ) (p : ℕ × ℕ) : Finset ℕ := ((Finset.Icc 1 N).erase p.1).erase p.2

theorem mem_twoHoleSets {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (S : Finset ℕ) :
    S ∈ twoHoleSets k N ↔ ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ N ∧
      PairHits k N a b ∧ S = omitPair N (a,b) := by
  classical
  simp only [twoHoleSets, Finset.mem_filter, Finset.mem_powersetCard]
  rw [card_sub_two_iff_erase_pair hN]
  constructor
  · rintro ⟨⟨a,b,ha,hab,hb,rfl⟩, hfree⟩
    exact ⟨a,b,ha,hab,hb,(two_holes_free_iff_hits hk).mp hfree,rfl⟩
  · rintro ⟨a,b,ha,hab,hb,hpair,rfl⟩
    exact ⟨⟨a,b,ha,hab,hb,rfl⟩,(two_holes_free_iff_hits hk).mpr hpair⟩

/-- Sorted hitting pairs correspond bijectively to complements with two omissions. -/
theorem omitPair_bijOn {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) :
    Set.BijOn (omitPair N) {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ N ∧ PairHits k N p.1 p.2}
      (twoHoleSets k N : Set (Finset ℕ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨ha,hab,hb,hpair⟩
    exact (mem_twoHoleSets hk hN _).mpr ⟨a,b,ha,hab,hb,hpair,rfl⟩
  · rintro ⟨a,b⟩ ⟨ha,hab,hb,_⟩ ⟨c,d⟩ ⟨hc,hcd,hd,_⟩ he
    have hp (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
        (x ≠ b ∧ x ≠ a) ↔ (x ≠ d ∧ x ≠ c) := by
      have hm : x ∈ omitPair N (a,b) ↔ x ∈ omitPair N (c,d) := by rw [he]
      simpa only [omitPair, Finset.mem_erase, hx, and_true] using hm
    have h1 := hp a (Finset.mem_Icc.mpr (by omega))
    have h2 := hp b (Finset.mem_Icc.mpr (by omega))
    apply Prod.ext <;> dsimp <;> omega
  · intro S hS
    obtain ⟨a,b,ha,hab,hb,hpair,he⟩ := (mem_twoHoleSets hk hN S).mp hS
    exact ⟨(a,b), ⟨ha,hab,hb,hpair⟩, he.symm⟩

theorem card_twoHoleSets_edge {k : ℕ} (hk : 3 ≤ k) :
    (twoHoleSets k (3*k-2)).card =
      if k%6 = 1 ∨ k%6 = 5 then 2 else if k%6 = 4 then 1 else 0 := by
  have h : {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 3*k-2 ∧ PairHits k (3*k-2) p.1 p.2} =
      (edgePairs k : Set (ℕ × ℕ)) := by
    ext ⟨a,b⟩
    exact mem_edgePairs.symm
  have hcard := (omitPair_bijOn (k := k) (N := 3*k-2) (by omega) (by omega)).ncard_eq
  rw [h, Set.ncard_coe_finset, Set.ncard_coe_finset] at hcard
  exact hcard.symm.trans (card_edgePairs hk)

end E142Finite


namespace E142Finite

private theorem edge_card_le_max {k N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hF : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Erdos142.r k N := by
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hF, rfl⟩

private theorem edge_max_mono (k : ℕ) {M N : ℕ} (h : M ≤ N) :
    Erdos142.r k M ≤ Erdos142.r k N := by
  apply csSup_le'
  rintro _ ⟨S, hS, hF, rfl⟩
  exact edge_card_le_max (hS.trans (Finset.Icc_subset_Icc le_rfl h)) hF

/-- At the first interval supporting step-three progressions, the existence of a two-hole
    transversal determines whether the maximum loses a second or a third point. -/
theorem strip_edge_eq {k : ℕ} (hk : 3 ≤ k) :
    Erdos142.r k (3*k-2) = if k%6 = 1 ∨ k%6 = 4 ∨ k%6 = 5 then 3*k-4 else 3*k-5 := by
  classical
  have pos : (twoHoleSets k (3*k-2)).Nonempty ↔ k%6 = 1 ∨ k%6 = 4 ∨ k%6 = 5 := by
    rw [← Finset.card_pos, card_twoHoleSets_edge hk]
    split_ifs <;> omega
  have hu := strip_upper (N := 3*k-2) hk (by omega)
  by_cases h : k%6 = 1 ∨ k%6 = 4 ∨ k%6 = 5
  · rw [if_pos h]
    obtain ⟨S, hS⟩ := pos.mpr h
    obtain ⟨hmem, hfree⟩ := Finset.mem_filter.mp hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hmem
    have := edge_card_le_max hsub hfree
    omega
  · rw [if_neg h]
    have hl := (strip_lower (N := 3*k-3) hk (by omega) (by omega)).trans
      (edge_max_mono k (show 3*k-3 ≤ 3*k-2 by omega))
    apply le_antisymm _ (by omega)
    apply csSup_le'
    rintro _ ⟨S, hS, hF, rfl⟩
    by_contra! hlarge
    have hle := (edge_card_le_max hS hF).trans hu
    have hcard : S.card = 3*k-2-2 := by omega
    exact h (pos.mp ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hS, hcard⟩, hF⟩⟩)

end E142Finite
