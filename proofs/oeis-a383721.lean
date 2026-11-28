import OMAStatements.S_oeis_a383721

open OMA.S_oeis_a383721

/-- A cube of side four admits a rectangle of area one at a strictly
nonintegral offset between three and four. -/
theorem cube_area_one : ∃ x : ℝ, 3 < x ∧ x < 4 ∧ area 1 x = 1 := by
  have continuous_area : Continuous (area 1) := by unfold area; fun_prop
  have left : 1 < area 1 3 := by
    calc
      (1 : ℝ) < 2 * Real.sqrt 1 := by norm_num
      _ ≤ 2 * Real.sqrt 17 :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by norm_num)) (by norm_num)
      _ = area 1 3 := by norm_num [area]
  have right : area 1 4 = 0 := by norm_num [area]
  have hin : (1 : ℝ) ∈ Set.Icc (area 1 4) (area 1 3) := ⟨by linarith, left.le⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' (by norm_num : (3 : ℝ) ≤ 4)
    continuous_area.continuousOn hin
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, he⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383721.main) := by
  intro h
  obtain ⟨x, hx, hy, ha⟩ := cube_area_one
  obtain ⟨m, _, rfl⟩ := h 1 (by decide) x (by linarith) (by norm_num; exact hy) 1
    (by simpa using ha)
  have h1 : 3 < m := by exact_mod_cast hx
  have h2 : m < 4 := by exact_mod_cast hy
  omega
