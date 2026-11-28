import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-!
# Restricted coloring bound for Erdős 142

For every subset of the shifted base-five grid with digits 0, 1 and 2,
counting digits equal to 1 gives the finite coloring bound proposed in event note 173573.
The last theorem combines that certificate with the extremal three-term bound.
It concerns this family of sets only.

For the related standard base-six construction, see Pohoata and Roche-Newton,
Four-term progression free sets with three-term progressions in all large subsets,
immediately after Theorem 1.3: https://www.ricam.oeaw.ac.at/files/reports/19/rep19-21.pdf.
-/

namespace OMA.DigitGrid

def grid : ℕ → Finset ℕ
  | 0 => {0}
  | m + 1 => ((grid m) ×ˢ Finset.range 3).image fun p => 5 * p.1 + p.2

lemma grid_cases {m x : ℕ} (hx : x ∈ grid (m + 1)) :
    x / 5 ∈ grid m ∧ x % 5 < 3 := by
  obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp h
  have h3 := Finset.mem_range.mp hv
  change (5 * u + v) / 5 ∈ grid m ∧ (5 * u + v) % 5 < 3
  exact ⟨by simpa only [show (5*u+v)/5 = u by omega] using hu, by omega⟩

/-- Number of base-five digits equal to one among the lowest m digits. -/
def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, x => ones m (x/5) + if x%5 = 1 then 1 else 0

lemma ones_le (m x : ℕ) : ones m x ≤ m := by
  induction m generalizing x with
  | zero => simp [ones]
  | succ m ih =>
    have := ih (x/5)
    simp only [ones]
    split <;> omega

lemma midpoint {m x y z : ℕ} (hx : x ∈ grid m) (hy : y ∈ grid m)
    (hz : z ∈ grid m) (hap : x + z = 2*y) :
    ones m x + ones m z ≤ 2 * ones m y ∧
      (ones m x + ones m z = 2 * ones m y → x = y ∧ z = y) := by
  induction m generalizing x y z with
  | zero =>
    simp [grid] at hx hy hz
    simp [hx, hy, hz, ones]
  | succ m ih =>
    obtain ⟨hX, hdX⟩ := grid_cases hx
    obtain ⟨hY, hdY⟩ := grid_cases hy
    obtain ⟨hZ, hdZ⟩ := grid_cases hz
    have hquot : x / 5 + z / 5 = 2 * (y / 5) := by omega
    have hrem : x % 5 + z % 5 = 2 * (y % 5) := by omega
    obtain ⟨hle, heq⟩ := ih hX hY hZ hquot
    simp only [ones]
    split_ifs <;> constructor <;> omega

lemma grid_card_le (m : ℕ) : (grid m).card ≤ 3 ^ m := by
  induction m with
  | zero => simp [grid]
  | succ m ih =>
    calc
      (grid (m + 1)).card ≤ ((grid m) ×ˢ Finset.range 3).card := Finset.card_image_le
      _ = (grid m).card * 3 := by simp
      _ ≤ 3 ^ (m + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right 3 ih

lemma color_cost (m : ℕ) : (m + 1) ^ 2 * 3 ^ m ≤ 4 * 5 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases h : m < 3
    · interval_cases m <;> decide
    · have hratio : 3 * (m + 2) ^ 2 ≤ 5 * (m + 1) ^ 2 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
        nlinarith
      calc
        (m + 1 + 1) ^ 2 * 3 ^ (m + 1) = (3 * (m + 2) ^ 2) * 3 ^ m := by ring
        _ ≤ (5 * (m + 1) ^ 2) * 3 ^ m := Nat.mul_le_mul_right _ hratio
        _ = 5 * ((m + 1) ^ 2 * 3 ^ m) := Nat.mul_assoc _ _ _
        _ ≤ 5 * (4 * 5 ^ m) := Nat.mul_le_mul_left 5 ih
        _ = 4 * 5 ^ (m + 1) := by ring

lemma grid_lt {m x : ℕ} (h : x ∈ grid m) : x < 5 ^ m := by
  induction m generalizing x with
  | zero => simpa [grid] using h
  | succ m ih =>
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have hx := ih ha
    have hd : b < 3 := Finset.mem_range.mp hb
    rw [pow_succ]
    change 5 * a + b < 5 ^ m * 5
    omega

lemma no_four {m a d : ℕ} (hd : 0 < d) (h : ∀ i < 4, a + i*d ∈ grid m) : False := by
  induction m generalizing a d with
  | zero =>
    have h₁ := h 1 (by decide)
    simp [grid] at h₁
    omega
  | succ m ih =>
    have test : ∀ (u v : Fin 5), (∀ i : Fin 4, (u.val + i.val*v.val) % 5 < 3) →
        v.val = 0 := by decide
    have hmod : d % 5 = 0 := by
      apply test ⟨a % 5, Nat.mod_lt _ (by decide)⟩ ⟨d % 5, Nat.mod_lt _ (by decide)⟩
      intro i
      have heq : (a % 5 + i.val*(d % 5)) % 5 = (a + i.val*d) % 5 :=
        (Nat.mod_modEq a 5).add ((Nat.mod_modEq d 5).mul_left i.val)
      exact heq ▸ (grid_cases (h i.val i.isLt)).2
    obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    apply ih (a := a / 5) (d := e) (by omega)
    intro i hi
    have htop := (grid_cases (h i hi)).1
    rwa [← Nat.mul_assoc, Nat.mul_comm i 5, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)] at htop

/-- Shift the grid into the project's interval [1,5^m]. -/
def shifted (m : ℕ) : Finset ℕ := (grid m).image (fun x => x+1)

lemma unshift {m x : ℕ} (hx : x ∈ shifted m) : 0 < x ∧ x-1 ∈ grid m := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  simpa using hu

lemma color_subset (m : ℕ) (A : Finset ℕ) (hA : A ⊆ shifted m) :
    A ⊆ Finset.Icc 1 (5^m) ∧
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ A) ∧
    ∃ c : ℕ → Fin (m+1), (m+1)^2 * A.card ≤ 4 * 5^m ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 3, a+i*d ∈ A ∧ c (a+i*d) = c a := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxpos, hxmem⟩ := unshift (hA hx)
    have := grid_lt hxmem
    exact Finset.mem_Icc.mpr (by omega)
  · rintro ⟨a,d,hd,ht⟩
    have ha : 0 < a := (unshift (hA (by simpa using ht 0 (by decide)))).1
    apply no_four (m := m) (a := a-1) hd
    intro i hi
    have hg := (unshift (hA (ht i hi))).2
    simpa only [show a - 1 + i*d = a + i*d - 1 by omega] using hg
  · let c : ℕ → Fin (m+1) := fun x => ⟨ones m (x-1), Nat.lt_succ_of_le (ones_le _ _)⟩
    refine ⟨c, ?_, ?_⟩
    · have hsize : A.card ≤ 3^m :=
        (Finset.card_le_card hA).trans (Finset.card_image_le.trans (grid_card_le m))
      exact (Nat.mul_le_mul_left _ hsize).trans (color_cost m)
    · rintro ⟨a,d,hd,ht⟩
      have hx : a ∈ A := by simpa using (ht 0 (by decide)).1
      have hy : a+d ∈ A := by simpa using (ht 1 (by decide)).1
      have hz : a+2*d ∈ A := (ht 2 (by decide)).1
      obtain ⟨hpos, hx'⟩ := unshift (hA hx)
      have h := (midpoint hx' (unshift (hA hy)).2 (unshift (hA hz)).2 (by omega)).2
      have cy := congrArg Fin.val (ht 1 (by decide)).2
      have cz := congrArg Fin.val (ht 2 (by decide)).2
      simp only [c, one_mul] at cy cz
      obtain ⟨he, _⟩ := h (by omega)
      omega

lemma card_le_colors_mul_r {N q : ℕ} {A : Finset ℕ} (c : ℕ → Fin q)
    (hA : A ⊆ Finset.Icc 1 N)
    (hmono : ¬ ∃ a d : ℕ, 0 < d ∧
      ∀ i < 3, a + i * d ∈ A ∧ c (a + i * d) = c a) :
    A.card ≤ q * Set.IsAPOfLengthFree.maxCard 3 N := by
  have H (b : Fin q) : (A.filter (fun x => c x = b)).card ≤
      Set.IsAPOfLengthFree.maxCard 3 N := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard
      ((Finset.filter_subset _ _).trans hA)
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a, d, hd, hp⟩
    have ha : c a = b := by
      simpa using (Finset.mem_filter.mp (hp 0 (by decide))).2
    apply hmono ⟨a, d, hd, ?_⟩
    intro i hi
    obtain ⟨hmem, hcolor⟩ := Finset.mem_filter.mp (hp i hi)
    exact ⟨hmem, hcolor.trans ha.symm⟩
  simpa [Nat.mul_comm] using Finset.card_le_mul_card_image_of_maps_to
    (f := c) (s := A) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (Set.IsAPOfLengthFree.maxCard 3 N) (fun b _ => H b)

/-- The finite integer version of the proposed exponent 2/3, for digit-grid subsets. -/
theorem grid_bound (m : ℕ) (A : Finset ℕ) (hA : A ⊆ shifted m) :
    A.card ^ 3 ≤ 4 * 5 ^ m * (Erdos142.r 3 (5 ^ m)) ^ 2 := by
  obtain ⟨hI, _, c, hcost, hc⟩ := color_subset m A hA
  have hcard := card_le_colors_mul_r c hI hc
  calc
    A.card ^ 3 = A.card * A.card ^ 2 := by ring
    _ ≤ A.card * ((m+1) * Erdos142.r 3 (5^m)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 2)
    _ = ((m+1)^2 * A.card) * (Erdos142.r 3 (5^m))^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hcost

end OMA.DigitGrid
