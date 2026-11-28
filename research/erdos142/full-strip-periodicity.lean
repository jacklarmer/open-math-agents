import FormalConjectures.ErdosProblems.«142»

/-!
# Periodic counts of progression-free sets with a prescribed number of missing points

For fixed `m ≥ 2` and `h ≥ 1`, consider the subsets of the interval
`[1,m*k-h]` that omit exactly `m-1` points and contain no nontrivial
arithmetic progression of length `k`. For every `k ≥ max m h` the count repeats
with period the least common multiple of the integers from 1 through `m`.
When `m ≤ h`, the least common multiple through `m−1` is already a period.
The same sorted deficit profiles work before and after either shift.
Consequently `Erdos142.r k (m*k-h)` attains the upper bound `m*k-h-(m-1)`
periodically, with the same respective periods.

Landman, Robertson and Culver, *Some New Exact van der Waerden Numbers*,
Integers 5(2) (2005), A10, Section 3, https://arxiv.org/abs/math/0507019,
give related threshold and extremal-coloring results. Sim, Tan and Wong,
*A note on the mixed van der Waerden number*, Bull. Korean Math. Soc. 58
(2021), 1341–1354, https://doi.org/10.4134/BKMS.b200718, further study
the range `m ≤ k` and its extremal colorings. General Presburger
counting gives eventual quasipolynomiality (K. Woods, Journal of Symbolic
Logic 80 (2015), https://arxiv.org/abs/1211.0020). Here the threshold,
period and identification of each admissible profile are explicit.
Left to Solve team notes #177034 and #178578 record the period for `h ≤ m`. Notes
#174915 and #176409 discuss three omitted points and `h=2`, respectively.
Notes #176351 and #178557 give more explicit counts in the two-hole and
three-hole cases, including #178557's three-hole formula on `3k ≤ N ≤ 4k−4`
(https://github.com/sturdy4days/open-math-agents/blob/6b955f184217de7870ffd15ff997b72c156712cf/research/Erdos142/ThreeHoles/ThreeHoles.md).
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

namespace E142Period

theorem sorted_holes_band {m h k : ℕ} (D : Finset ℕ) (hc : D.card = m-1)
    (hm : 2 ≤ m) (hh : 1 ≤ h) (hhk : h ≤ k) (hmk : m ≤ k)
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
    (hhk : h ≤ k) (hmk : m ≤ k) (hS : S ⊆ Finset.Icc 1 (m*k-h))
    (hcard : S.card = m*k-h-(m-1)) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ∃! P : Fin (m-1) → Fin h, Finset.Icc 1 (m*k-h) \ S = holeSet k P := by
  classical
  let D := Finset.Icc 1 (m*k-h) \ S
  have hroom : m-1 ≤ m*k-h := by
    have := Nat.add_le_mul hm (hm.trans hmk)
    omega
  have hc : D.card = m-1 := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset hS, Nat.card_Icc, hcard]
    omega
  have hit (s : ℕ) (hs : 0 < s) (hend : s+k-1 ≤ m*k-h) :
      ∃ x ∈ D, s ≤ x ∧ x < s+k := by
    obtain ⟨x, lo, up, miss⟩ := missedConsecutive (by omega : 1 < k) hfree s
    exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), miss⟩, lo, up⟩
  have band := sorted_holes_band D hc hm hh hhk hmk hit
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
  exact holeSet_injective hhk (hQ.symm.trans heq)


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
    (hhk : h ≤ k) (hmk : m ≤ k) (hS : S ⊆ Finset.Icc 1 (m*k-h))
    (hcard : S.card = m*k-h-(m-1)) (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (i : Fin (m-1)) : ∃! x : ℕ, x ∈ Finset.Icc 1 (m*k-h) \ S ∧
      (i.val+1)*k-(h-1) ≤ x ∧ x ≤ (i.val+1)*k := by
  obtain ⟨P, hp, -⟩ := profile_unique hm hh hhk hmk hS hcard hfree
  rw [hp]
  exact holeSet_unique_band hhk P i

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

theorem validSets_eq_image {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h) (hhk : h ≤ k) (hmk : m ≤ k) :
    validSets m h k = (validProfiles m h k).image (profileSet k) := by
  classical
  ext S
  simp only [validSets, validProfiles, Finset.mem_image, Finset.mem_filter,
    Finset.mem_powersetCard, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hsub,hcard⟩,hf⟩
    obtain ⟨P,hP,-⟩ := profile_unique hm hh hhk hmk hsub hcard hf
    have hrec : profileSet k P = S := by
      rw [profileSet, ← hP, Finset.sdiff_sdiff_eq_self hsub]
    exact ⟨P,(profileSet_free_iff_hits (hm.trans hmk) P).mp (hrec ▸ hf),hrec⟩
  · rintro ⟨P,hP,rfl⟩
    exact ⟨⟨Finset.sdiff_subset, profileSet_card hhk P⟩,
      (profileSet_free_iff_hits (hm.trans hmk) P).mpr hP⟩

theorem validSets_card_eq_validProfiles {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhk : h ≤ k) (hmk : m ≤ k) : (validSets m h k).card = (validProfiles m h k).card := by
  rw [validSets_eq_image hm hh hhk hmk, Finset.card_image_of_injective _
    (profileSet_injective hhk)]

end E142Period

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

theorem empty_lane_iff {m h k r d : ℕ} (hm : 2 ≤ m) (_hh : 1 ≤ h) (hhk : h ≤ k)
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

namespace E142Period

theorem profileHits_monotone {m h k : ℕ} (hm : 2 ≤ m) (hhk : h ≤ k) (hmk : m ≤ k)
    {P : Fin (m-1) → Fin h} (hhits : ProfileHits m h k P) : Monotone P := by
  obtain _ | _ | m := m <;> try omega
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  by_contra! hfail
  let a := i.castSucc
  let b := i.succ
  have horder := holePoint_strictMono hhk P
  have hgap : holePoint k P a + k < holePoint k P b := by
    change (P i.succ).val < (P i.castSucc).val at hfail
    have hab := (P i.castSucc).isLt
    dsimp [holePoint,a,b]
    simp only [Nat.add_one_mul]
    omega
  have hend := (Finset.mem_Icc.mp (holePoint_mem hhk P b)).2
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
lemma lane_eligible_iff {m h k d r : ℕ} (hm : 2 ≤ m) (hhk : h ≤ k) (hk : m ≤ k)
    (hdm : d ≤ m) (hr : 1 ≤ r) (hrd : r ≤ d) : r+(k-1)*d ≤ m*k-h ↔ d < m ∨ r ≤ m-h := by
  have hk' : 1 ≤ k := by omega
  have hN : h ≤ m*k := hhk.trans (Nat.le_mul_of_pos_left k (by omega))
  have he := pred_mul_shift hk' d
  rcases lt_or_eq_of_le hdm with hlt | rfl
  · have hb := Nat.mul_le_mul_left k (show d+1 ≤ m by omega)
    rw [Nat.mul_succ, Nat.mul_comm k m] at hb
    omega
  · rw [Nat.mul_comm k d] at he
    omega

theorem profileHits_iff_lanes {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h) (hhk : h ≤ k)
    (hk : m ≤ k) (P : Fin (m-1) → Fin h) :
    ProfileHits m h k P ↔ ∀ d r : ℕ, 1 ≤ d → d ≤ m → 1 ≤ r → r ≤ d →
      (d < m ∨ r ≤ m-h) → LaneHits k (m*k-h) d r (holeSet k P) := by
  rw [profileHits_iff_all_lanes]
  constructor
  · intro H d r hd hdm hr hrd hel
    exact H d r hd hr hrd ((lane_eligible_iff hm hhk hk hdm hr hrd).mpr hel)
  · intro H d r hd hr hrd he
    have hdm := lane_step_bound hm hh hk hr he
    exact H d r hd hdm hr hrd ((lane_eligible_iff hm hhk hk hdm hr hrd).mp he)

end E142Period

namespace E142Period

private theorem laneGaps_image_iff {ι : Type*} [LinearOrder ι] {f g : ι → ℕ}
    {k N k' N' d r : ℕ} (S : Finset ι) (hf : StrictMono f) (hg : StrictMono g)
    (he : N < r+(k-1)*d ↔ N' < r+(k'-1)*d)
    (hfirst : ∀ i, f i ≤ d*k ↔ g i ≤ d*k')
    (hlast : ∀ i, N < f i+d*k ↔ N' < g i+d*k')
    (hgap : ∀ i j, i < j → (f j ≤ f i+d*k ↔ g j ≤ g i+d*k')) :
    LaneGaps k N d r (S.image f) ↔ LaneGaps k' N' d r (S.image g) := by
  classical
  simp only [LaneGaps, Finset.image_eq_empty, Finset.exists_mem_image, Finset.forall_mem_image,
    hf.lt_iff_lt, hg.lt_iff_lt, he, hfirst, hlast]
  apply or_congr_right
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro H i hi j hj hij hnone
    exact (hgap i j hij).mp (H hi hj hij hnone)
  · intro H i hi j hj hij hnone
    exact (hgap i j hij).mpr (H hi hj hij hnone)

private def laneIndices {m h : ℕ} (k d r : ℕ) (P : Fin (m-1) → Fin h) : Finset (Fin (m-1)) :=
  Finset.univ.filter (fun i => holePoint k P i % d = r % d)

private theorem laneHoles_eq_image {m h k d r : ℕ} (hk : h ≤ k) (P : Fin (m-1) → Fin h) :
    laneHoles (m*k-h) d r (holeSet k P) = (laneIndices k d r P).image (holePoint k P) := by
  ext x
  simp only [laneHoles, holeSet, laneIndices, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i,rfl⟩,_,_,hr⟩
    exact ⟨i,hr,rfl⟩
  · rintro ⟨i,hr,rfl⟩
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (holePoint_mem hk P i)
    exact ⟨⟨i,rfl⟩,hl,hu,hr⟩

private theorem laneHits_profile_periodic {m h k L d r : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhk : h ≤ k) (hmk : m ≤ k) (_hd : 1 ≤ d) (hdm : d ≤ m) (hr : 1 ≤ r)
    (hrd : r ≤ d) (hL : d ∣ L) (P : Fin (m-1) → Fin h) (hP : Monotone P) :
    LaneHits k (m*k-h) d r (holeSet k P) ↔ LaneHits (k+L) (m*(k+L)-h) d r (holeSet (k+L) P) := by
  have hk' : h ≤ k+L := by omega
  have hm' : m ≤ k+L := by omega
  have hi : laneIndices (k+L) d r P = laneIndices k d r P := by
    ext i
    simp only [laneIndices, Finset.mem_filter, Finset.mem_univ, true_and, holePoint_add_mod hhk P i hL]
  rw [laneHits_iff_gaps _ (by omega) hr hrd, laneHits_iff_gaps _ (by omega) hr hrd,
    laneHoles_eq_image hhk P, laneHoles_eq_image hk' P, hi]
  apply laneGaps_image_iff _ (holePoint_strictMono hhk P) (holePoint_strictMono hk' P)
  · exact (empty_lane_iff hm hh hhk hmk hr hrd hdm).trans (empty_lane_iff hm hh hk' hm' hr hrd hdm).symm
  · intro i
    exact (first_gap_iff hhk P i d).trans (first_gap_iff hk' P i d).symm
  · intro i
    have hl := last_gap_iff hhk P i d
    have hr' := last_gap_iff hk' P i d
    omega
  · intro i j hij
    exact (inner_gap_iff hhk P hP hij.le d).trans (inner_gap_iff hk' P hP hij.le d).symm

/-- Adding a common multiple of the steps `1,…,m` preserves the validity of a fixed profile. -/
theorem profile_hits_periodic {m h k L : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h) (hhk : h ≤ k)
    (hmk : m ≤ k) (hL : ∀ d : ℕ, 1 ≤ d → d ≤ m → d ∣ L)
    (P : Fin (m-1) → Fin h) (hP : Monotone P) :
    ProfileHits m h k P ↔ ProfileHits m h (k+L) P := by
  rw [profileHits_iff_lanes hm hh hhk hmk P, profileHits_iff_lanes hm hh (by omega) (by omega) P]
  constructor
  · intro H d r hd hdm hr hrd hactive
    exact (laneHits_profile_periodic hm hh hhk hmk hd hdm hr hrd (hL d hd hdm) P hP).mp
      (H d r hd hdm hr hrd hactive)
  · intro H d r hd hdm hr hrd hactive
    exact (laneHits_profile_periodic hm hh hhk hmk hd hdm hr hrd (hL d hd hdm) P hP).mpr
      (H d r hd hdm hr hrd hactive)

end E142Period

namespace E142Period

/-- A period for the finite list of profiles, given by the lcm of the possible steps. -/
def profilePeriod (m : ℕ) : ℕ := (Finset.Icc 1 m).lcm id

theorem profilePeriod_pos (m : ℕ) : 0 < profilePeriod m := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro x hx
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hx).1

theorem step_dvd_period {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) : d ∣ profilePeriod m :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hd,hdm⟩)

/-- The full set of admissible profiles repeats from `k=max m h` on. -/
theorem validProfiles_periodic {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhk : h ≤ k) (hmk : m ≤ k) :
    validProfiles m h k = validProfiles m h (k+profilePeriod m) := by
  classical
  ext P
  simp only [validProfiles, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    exact (profile_hits_periodic hm hh hhk hmk (fun _ => step_dvd_period) P
      (profileHits_monotone hm hhk hmk hp)).mp hp
  · intro hp
    exact (profile_hits_periodic hm hh hhk hmk (fun _ => step_dvd_period) P
      (profileHits_monotone hm (by omega) (by omega) hp)).mpr hp

/-- Exact period identity for the number of AP-free sets that omit precisely `m-1` points. -/
theorem validSets_card_periodic {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhk : h ≤ k) (hmk : m ≤ k) :
    (validSets m h k).card = (validSets m h (k+profilePeriod m)).card := by
  rw [validSets_card_eq_validProfiles hm hh hhk hmk,
    validSets_card_eq_validProfiles hm hh (by omega) (by omega), validProfiles_periodic hm hh hhk hmk]

end E142Period

namespace E142Period

/-- When at least `m` points have been trimmed from the interval length, no
length-`k` progression of step `m` fits. Only the steps below `m` need to
divide the period. -/
theorem profile_hits_periodic_small {m h k L : ℕ} (hm : 2 ≤ m) (hmh : m ≤ h)
    (hhk : h ≤ k) (hL : ∀ d : ℕ, 1 ≤ d → d < m → d ∣ L)
    (P : Fin (m-1) → Fin h) (hP : Monotone P) :
    ProfileHits m h k P ↔ ProfileHits m h (k+L) P := by
  have hh : 1 ≤ h := by omega
  have hmk : m ≤ k := hmh.trans hhk
  rw [profileHits_iff_lanes hm hh hhk hmk P,
    profileHits_iff_lanes hm hh (show h ≤ k+L by omega) (show m ≤ k+L by omega) P]
  constructor
  · intro H d r hd hdm hr hrd hel
    exact (laneHits_profile_periodic hm hh hhk hmk hd hdm hr hrd
      (hL d hd (by omega)) P hP).mp (H d r hd hdm hr hrd hel)
  · intro H d r hd hdm hr hrd hel
    exact (laneHits_profile_periodic hm hh hhk hmk hd hdm hr hrd
      (hL d hd (by omega)) P hP).mpr (H d r hd hdm hr hrd hel)

/-- In the range `m ≤ h ≤ k`, shifting by `lcm(1,…,m−1)` preserves the
admissible deficit profiles themselves. -/
theorem validProfiles_periodic_small {m h k : ℕ} (hm : 2 ≤ m) (hmh : m ≤ h)
    (hhk : h ≤ k) :
    validProfiles m h k = validProfiles m h (k+profilePeriod (m-1)) := by
  classical
  ext P
  simp only [validProfiles, Finset.mem_filter, Finset.mem_univ, true_and]
  have dv (d : ℕ) (hd : 1 ≤ d) (hlt : d < m) : d ∣ profilePeriod (m-1) :=
    step_dvd_period hd (by omega)
  constructor
  · intro hp
    exact (profile_hits_periodic_small hm hmh hhk dv P
      (profileHits_monotone hm hhk (hmh.trans hhk) hp)).mp hp
  · intro hp
    exact (profile_hits_periodic_small hm hmh hhk dv P
      (profileHits_monotone hm (by omega) (by omega) hp)).mpr hp

/-- The reduced period also preserves the number of progression-free sets. -/
theorem validSets_card_periodic_small {m h k : ℕ} (hm : 2 ≤ m) (hmh : m ≤ h)
    (hhk : h ≤ k) :
    (validSets m h k).card = (validSets m h (k+profilePeriod (m-1))).card := by
  rw [validSets_card_eq_validProfiles hm (by omega) hhk (hmh.trans hhk),
    validSets_card_eq_validProfiles hm (by omega) (by omega) (by omega),
    validProfiles_periodic_small hm hmh hhk]

end E142Period

namespace E142Period

/-- Disjoint blocks of length `k` in the interval require distinct missing points. -/
theorem card_le_sub_blocks {b k N : ℕ} {S : Finset ℕ} (hk : 1 < k)
    (hfit : b*k ≤ N) (hS : S ⊆ Finset.Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ N-b := by
  classical
  choose f hflo hfhi hfmiss using fun i : Fin b => missedConsecutive hk hf (i.val*k+1)
  have hmono : StrictMono f := by
    intro i j hij
    have hblock := Nat.mul_le_mul_right k (show i.val+1 ≤ j.val from hij)
    rw [Nat.succ_mul] at hblock
    have := hfhi i
    have := hflo j
    omega
  have hsub : Finset.univ.image f ⊆ Finset.Icc 1 N \ S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    have hblock := Nat.mul_le_mul_right k (show i.val+1 ≤ b from i.isLt)
    rw [Nat.succ_mul] at hblock
    have := hfhi i
    have := hflo i
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), hfmiss i⟩
  have hholes := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin,
    Finset.card_sdiff_of_subset hS, Nat.card_Icc] at hholes
  have hsize := Finset.card_le_card hS
  rw [Nat.card_Icc] at hsize
  omega

theorem profile_packing_bound {m h k : ℕ} {S : Finset ℕ} (hk : 1 < k) (hhk : h ≤ k)
    (hS : S ⊆ Finset.Icc 1 (m*k-h)) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ m*k-h-(m-1) := by
  apply card_le_sub_blocks hk _ hS hf
  cases m with
  | zero => simp
  | succ n => simpa only [Nat.succ_sub_one, Nat.succ_mul] using
      (show n*k ≤ n*k+k-h by omega)

end E142Period

namespace E142Period

/-- The first `m−1` disjoint blocks of length `k` each force one missing point. -/
theorem r_le_packingBound {m h k : ℕ} (hk : 1 < k) (hhk : h ≤ k) :
    Erdos142.r k (m*k-h) ≤ m*k-h-(m-1) := by
  apply csSup_le'
  rintro _ ⟨S, hS, hf, rfl⟩
  exact profile_packing_bound hk hhk hS hf

/-- Attaining the packing bound is equivalent to having at least one admissible set. -/
theorem packing_attained_iff_card_pos {m h k : ℕ} (hm : 2 ≤ m) (hhk : h ≤ k)
    (hmk : m ≤ k) :
    Erdos142.r k (m*k-h) = m*k-h-(m-1) ↔ 0 < (validSets m h k).card := by
  classical
  have hk : 1 < k := by omega
  constructor
  · intro hmax
    by_contra! hz
    have hpos : 0 < m*k-h-(m-1) := by
      have := Nat.add_le_mul hm (hm.trans hmk)
      omega
    have hdrop : Erdos142.r k (m*k-h) ≤ m*k-h-(m-1)-1 := by
      apply csSup_le'
      rintro _ ⟨S, hs, hf, rfl⟩
      have hu := profile_packing_bound hk hhk hs hf
      by_contra! hlarge
      have hmem : S ∈ validSets m h k := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hs, by omega⟩, hf⟩
      exact (not_lt_of_ge hz) (Finset.card_pos.mpr ⟨S, hmem⟩)
    omega
  · intro hpos
    obtain ⟨S, hmem⟩ := Finset.card_pos.mp hpos
    obtain ⟨hcard, hf⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hs, heq⟩ := Finset.mem_powersetCard.mp hcard
    apply le_antisymm (r_le_packingBound hk hhk)
    change _ ≤ sSup {Finset.card U | (U) (_ : U ⊆ Finset.Icc 1 (m*k-h))
      (_ : (U : Set ℕ).IsAPOfLengthFree k)}
    apply le_csSup
    · refine ⟨m*k-h-(m-1), ?_⟩
      rintro _ ⟨U, hU, hfree, rfl⟩
      exact profile_packing_bound hk hhk hU hfree
    · exact ⟨S, hs, hf, heq⟩

/-- The official extremal cardinality attains its packing bound periodically. -/
theorem packing_attained_periodic {m h k : ℕ} (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hhk : h ≤ k) (hmk : m ≤ k) :
    (Erdos142.r k (m*k-h) = m*k-h-(m-1)) ↔
      Erdos142.r (k+profilePeriod m) (m*(k+profilePeriod m)-h) =
        m*(k+profilePeriod m)-h-(m-1) := by
  rw [packing_attained_iff_card_pos hm hhk hmk,
    packing_attained_iff_card_pos hm (by omega) (by omega),
    validSets_card_periodic hm hh hhk hmk]

/-- For `m ≤ h ≤ k`, the lcm through `m−1` is a period for packing-bound attainment. -/
theorem packing_attained_periodic_small {m h k : ℕ} (hm : 2 ≤ m) (hmh : m ≤ h)
    (hhk : h ≤ k) :
    (Erdos142.r k (m*k-h) = m*k-h-(m-1)) ↔
      Erdos142.r (k+profilePeriod (m-1)) (m*(k+profilePeriod (m-1))-h) =
        m*(k+profilePeriod (m-1))-h-(m-1) := by
  rw [packing_attained_iff_card_pos hm hhk (hmh.trans hhk),
    packing_attained_iff_card_pos hm (by omega) (by omega),
    validSets_card_periodic_small hm hmh hhk]

end E142Period
