import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1

open Filter Asymptotics

private theorem count_littleO (P : ℕ → Prop) [DecidablePred P]
    (bound : ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ x : ℕ, N ≤ x →
      (m : ℝ) * (((Finset.range (x+1)).filter P).card : ℝ) * Real.log x ≤ x) :
    (fun x : ℕ => (({p | P p} ∩ Set.Icc 0 x).ncard : ℝ)) =o[atTop]
      (fun x => (x : ℝ) / Real.log x) := by
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / ε)
  have pm : 0 < (m : ℝ) := (by positivity : 0 < 1/ε).trans hm
  have positive : 0 < m := by exact_mod_cast pm
  have scale : 1 ≤ ε * (m : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hm
    linarith only [h]
  obtain ⟨N,hN,upper⟩ := bound m positive
  filter_upwards [eventually_ge_atTop N] with x hx
  have logpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  let a := (((Finset.range (x+1)).filter P).card : ℝ)
  have nonneg : 0 ≤ a * Real.log x := by dsimp [a]; positivity
  have same : {p | P p} ∩ Set.Icc 0 x = ((Finset.range (x+1)).filter P : Set ℕ) := by
    ext p
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_Icc,Nat.zero_le,true_and,
      Finset.mem_coe,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
    exact and_comm
  change ‖(({p | P p} ∩ Set.Icc 0 x).ncard : ℝ)‖ ≤ ε * ‖(x : ℝ) / Real.log x‖
  rw [same,Set.ncard_coe_finset,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),←mul_div_assoc]
  apply (le_div_iff₀ logpos).mpr
  calc a * Real.log x ≤ (ε * m) * (a * Real.log x) := by
          simpa using mul_le_mul_of_nonneg_right scale nonneg
    _ = ε * ((m : ℝ) * a * Real.log x) := by ring
    _ ≤ ε * x := mul_le_mul_of_nonneg_left (upper x hx) hε.le

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1.H1 := by
  classical
  intro h
  exact count_littleO _ h
