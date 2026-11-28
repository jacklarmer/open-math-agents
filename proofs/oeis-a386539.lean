import OMAStatements.S_oeis_a386539

/-!
At the rational center used below the entire lattice hull has strictly
larger area than the lattice hull at the origin. Denominator clearing
reduces every membership test to an integer inequality, after which Lean
computes both twice-areas exactly.
-/

namespace HuberCert

open OMA.S_oeis_a386539

def insideInt (a b : ℕ) (d u v : ℤ) (p : ℤ × ℤ) : Bool :=
  decide ((b : ℤ)^2 * (d*p.1-u)^2 + (a : ℤ)^2 * (d*p.2-v)^2 ≤
    ((a : ℤ)*(b : ℤ)*d)^2)

lemma inside_rat (a b : ℕ) (d u v : ℤ) (hd : 0 < d) (p : ℤ × ℤ) :
    inside a b ((u : ℝ)/d) ((v : ℝ)/d) p = insideInt a b d u v p := by
  classical
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have scale :
      ((b : ℝ)^2 * ((p.1 : ℝ) - (u : ℝ)/d)^2 +
       (a : ℝ)^2 * ((p.2 : ℝ) - (v : ℝ)/d)^2) * (d : ℝ)^2 =
      (b : ℝ)^2 * ((d : ℝ)*p.1-u)^2 + (a : ℝ)^2 * ((d : ℝ)*p.2-v)^2 := by
    field_simp [ne_of_gt hdR]
  simp only [inside, insideInt, decide_eq_decide]
  rw [← mul_le_mul_iff_of_pos_right (sq_pos_of_pos hdR), scale,
    ← mul_pow ((a : ℝ) * b) (d : ℝ) 2]
  exact_mod_cast Iff.rfl

def areaInt (a b : ℕ) (d u v : ℤ) : ℕ :=
  hullArea2 ((grid a b).filter (insideInt a b d u v))

lemma area_rat (a b : ℕ) (d u v : ℤ) (hd : 0 < d) :
    area2 a b ((u : ℝ)/d) ((v : ℝ)/d) = areaInt a b d u v := by
  have he : inside a b ((u : ℝ)/d) ((v : ℝ)/d) = insideInt a b d u v :=
    funext (inside_rat a b d u v hd)
  simp only [area2, areaInt, he]

set_option maxRecDepth 12000 in
theorem integer_areas :
    areaInt 4 3 4 2 1 = 60 ∧ areaInt 4 3 1 0 0 = 56 := by decide +kernel

theorem translated : area2 4 3 (2/4) (1/4) = 60 := by
  simpa using (area_rat 4 3 4 2 1 (by decide)).trans integer_areas.1

theorem centered : area2 4 3 0 0 = 56 := by
  simpa using (area_rat 4 3 1 0 0 (by decide)).trans integer_areas.2

end HuberCert

open OMA.S_oeis_a386539

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386539.main) := by
  intro h
  have contra := h 4 3 (by decide) (by decide) (2/4) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [HuberCert.translated, HuberCert.centered] at contra
  omega
