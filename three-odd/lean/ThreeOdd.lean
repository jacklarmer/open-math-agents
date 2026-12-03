import ThreeOddPump

/-!
# Three odd circuits and a four-circuit

The triangle insertion and reflection are adapted from EmircanEsen's registered
`arxiv-1908.11300.R1` reduction (lefttosolve2/open-math-agents#46084), Git blob b339bb9da0db7eea882002184b1a87850aa21dfe.
An explicit labeling of the directed five- and four-circuits omits both unit
differences, so two triangle insertions can be interleaved with arbitrary pumping.
-/

namespace GDLConstruction

open OMA.S_arxiv_1908_11300

theorem attach_triangle {ks : List ℕ} (hm : 1 ≤ ks.sum)
    (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hno1 : ∀ v, (f (next v) : ℤ) - f v ≠ 1) :
    ∃ f' : Vert (3 :: ks) → ℕ,
      (∀ v, f' v < (3 :: ks).sum) ∧
      Function.Injective f' ∧
      (Function.Injective fun v => (f' (next v) : ℤ) - f' v) ∧
      f' ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩ = 0 ∧
      f' ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ = (3 :: ks).sum - 2 ∧
      (∀ v, (f' (next v) : ℤ) - f' v = -1 → ∃ u, (f (next u) : ℤ) - f u = -1) := by
  let m := ks.sum
  let c0 : ℕ → ℕ := fun j => if j = 0 then m + 1 else if j = 1 then m + 2 else 0
  let f' : Vert (3 :: ks) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 => c0 j.1
    | i' + 1 => f ⟨⟨i', by simpa using hi⟩, j⟩ + 1
  have hf'_bound : ∀ v, f' v < (3 :: ks).sum := by
    intro ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero =>
      change c0 j.1 < 3 + m
      dsimp only [c0]; split_ifs <;> omega
    | succ i' =>
      have := hbound ⟨⟨i', by simpa using hi⟩, j⟩
      change f ⟨⟨i', by simpa using hi⟩, j⟩ + 1 < 3 + m
      omega
  have hf'_inj : Function.Injective f' := by
    intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero =>
        change c0 j₁.1 = c0 j₂.1 at hEq
        have hj1 : j₁.1 < 3 := j₁.2; have hj2 : j₂.1 < 3 := j₂.2
        have hj : j₁ = j₂ := Fin.ext (by dsimp only [c0] at hEq; split_ifs at hEq <;> omega)
        subst hj; rfl
      | succ i₂' =>
        change c0 j₁.1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
        dsimp only [c0] at hEq; split_ifs at hEq <;> omega
    | succ i₁' =>
      cases i₂ with
      | zero =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 1 = c0 j₂.1 at hEq
        have := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
        dsimp only [c0] at hEq; split_ifs at hEq <;> omega
      | succ i₂' =>
        change f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ + 1 = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ + 1 at hEq
        have hv := hinj (show f ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩ = f ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩ by omega)
        have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
        subst h1
        have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
        subst h2; rfl
  have hf'_diff0 : ∀ j : Fin 3,
      (f' (next ⟨⟨0, by simp⟩, j⟩) : ℤ) - f' ⟨⟨0, by simp⟩, j⟩ =
        if j.1 = 0 then 1 else if j.1 = 1 then -(m + 2 : ℤ) else (m + 1 : ℤ) := by
    intro ⟨j, hj⟩
    change (c0 (finRotate 3 ⟨j, hj⟩).1 : ℤ) - (c0 j : ℤ) = _
    rw [finRotate_val]
    interval_cases j <;> simp [c0] <;> omega
  have hf'_diffS : ∀ (i' : ℕ) (hi : i' + 1 < (3 :: ks).length) (j : Fin (ks[i']'(by simpa using hi))),
      (f' (next ⟨⟨i' + 1, hi⟩, j⟩) : ℤ) - f' ⟨⟨i' + 1, hi⟩, j⟩ =
        (f (next ⟨⟨i', by simpa using hi⟩, j⟩) : ℤ) - f ⟨⟨i', by simpa using hi⟩, j⟩ := by
    intro i' hi j
    change ((f (next ⟨⟨i', by simpa using hi⟩, j⟩) + 1 : ℕ) : ℤ) -
      ((f ⟨⟨i', by simpa using hi⟩, j⟩ + 1 : ℕ) : ℤ) = _
    omega
  have hneg : ∀ v, (f' (next v) : ℤ) - f' v = -1 → ∃ u, (f (next u) : ℤ) - f u = -1 := by
    rintro ⟨⟨i, hi⟩, j⟩ hv
    cases i with
    | zero =>
      rw [hf'_diff0 j] at hv
      split_ifs at hv <;> omega
    | succ i' => exact ⟨⟨⟨i', by simpa using hi⟩, j⟩, (hf'_diffS i' hi j).symm.trans hv⟩
  refine ⟨f', hf'_bound, hf'_inj, ?_, rfl, ?_, hneg⟩
  swap
  · change m + 1 = 3 + m - 2; omega
  intro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero =>
    cases i₂ with
    | zero =>
      rw [hf'_diff0 j₁, hf'_diff0 j₂] at hEq
      have hj1 : j₁.1 < 3 := j₁.2; have hj2 : j₂.1 < 3 := j₂.2
      have hj : j₁ = j₂ := Fin.ext (by split_ifs at hEq <;> omega)
      subst hj; rfl
    | succ i₂' =>
      rw [hf'_diff0 j₁, hf'_diffS i₂' hi₂ j₂] at hEq
      have hb1 := hbound (next ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩)
      have hb2 := hbound ⟨⟨i₂', by simpa using hi₂⟩, j₂⟩
      split_ifs at hEq
      · exact absurd hEq.symm (hno1 _)
      · omega
      · omega
  | succ i₁' =>
    cases i₂ with
    | zero =>
      rw [hf'_diffS i₁' hi₁ j₁, hf'_diff0 j₂] at hEq
      have hb1 := hbound (next ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩)
      have hb2 := hbound ⟨⟨i₁', by simpa using hi₁⟩, j₁⟩
      split_ifs at hEq
      · exact absurd hEq (hno1 _)
      · omega
      · omega
    | succ i₂' =>
      rw [hf'_diffS i₁' hi₁ j₁, hf'_diffS i₂' hi₂ j₂] at hEq
      have hv := hdiff hEq
      have h1 : i₁' = i₂' := congrArg (fun x => x.1.1) hv
      subst h1
      have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj hv).2
      subst h2; rfl


/-- A graph omitting difference −1 admits one extra odd cycle of any prescribed length. -/
theorem add_last_odd {ks : List ℕ} (hN : 1 ≤ ks.sum) (t : ℕ)
    (f : Vert ks → ℕ) (hb : ∀ v, f v < ks.sum) (hi : Function.Injective f)
    (hd : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hminus : ∀ v, (f (next v) : ℤ) - f v ≠ -1) :
    HasGDL ((3 + 2*t) :: ks) := by
  let g : Vert ks → ℕ := fun v => ks.sum - 1 - f v
  have hgb : ∀ v, g v < ks.sum := fun v => by have := hb v; dsimp [g]; omega
  have hgi : Function.Injective g := fun u v he => by
    have := hb u; have := hb v; dsimp [g] at he; exact hi (by omega)
  have hge : ∀ v, (g (next v) : ℤ) - g v = -((f (next v) : ℤ) - f v) := fun v => by
    have := hb v; have := hb (next v); dsimp [g]; omega
  have hgd : Function.Injective fun v => (g (next v) : ℤ) - g v := by
    intro u v huv
    dsimp only at huv
    rw [hge, hge] at huv
    exact hd (show (f (next u) : ℤ) - f u = (f (next v) : ℤ) - f v by omega)
  have hno : ∀ v, (g (next v) : ℤ) - g v ≠ 1 := by
    intro v hv
    rw [hge] at hv
    exact hminus v (by omega)
  obtain ⟨f₁, hb₁, hi₁, hd₁, e₁, e₂, _⟩ := attach_triangle hN g hgb hgi hgd hno
  obtain ⟨f₂, hb₂, hi₂, hd₂, _⟩ := pump (by decide : 3 ≤ 3) t f₁ hb₁ hi₁ hd₁
    (Or.inr ⟨e₁, e₂⟩)
  exact of_nat f₂ hb₂ hi₂ hd₂

/-- Any labeling avoiding both unit differences admits two additional arbitrary odd cycles. -/
theorem add_two_odds {ks : List ℕ} (hN : 1 ≤ ks.sum) (b c : ℕ)
    (f : Vert ks → ℕ) (hb : ∀ v, f v < ks.sum) (hi : Function.Injective f)
    (hd : Function.Injective fun v => (f (next v) : ℤ) - f v)
    (hplus : ∀ v, (f (next v) : ℤ) - f v ≠ 1)
    (hminus : ∀ v, (f (next v) : ℤ) - f v ≠ -1) :
    HasGDL ((3 + 2*c) :: (3 + 2*b) :: ks) := by
  obtain ⟨g, hgb, hgi, hgd, e₁, e₂, hgu⟩ := attach_triangle hN f hb hi hd hplus
  obtain ⟨h, hhb, hhi, hhd, hhu⟩ := pump (by decide : 3 ≤ 3) b g hgb hgi hgd
    (Or.inr ⟨e₁, e₂⟩)
  apply add_last_odd (by simp; omega) c h hhb hhi hhd
  intro v hv
  obtain ⟨w, hw⟩ := hhu (-1) (by decide) (by decide) v hv
  obtain ⟨u, hu⟩ := hgu w hw
  exact hminus u hu

/-- One circuit of length 5 + 2a with a four-circuit and two arbitrary odd circuits. -/
theorem triple_long (a b c : ℕ) : HasGDL [3 + 2*c, 3 + 2*b, 5 + 2*a, 4] := by
  let f : Vert [5, 4] → ℕ := fun ⟨i, j⟩ =>
    match i.1, j.1 with
    | 0, 0 => 8 | 0, 1 => 4 | 0, 2 => 2 | 0, 3 => 7 | 0, _ => 1
    | _, 0 => 0 | _, 1 => 6 | _, 2 => 3 | _, _ => 5
  have hplus : ∀ v, (f (next v) : ℤ) - f v ≠ 1 := by
    intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  have hminus : ∀ v, (f (next v) : ℤ) - f v ≠ -1 := by
    intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide
  obtain ⟨g, hb, hi, hd, hgu⟩ := pump (by decide : 3 ≤ 5) a f
    (by intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide)
    (by intro ⟨i, j⟩ ⟨i', j'⟩; fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> decide)
    (by intro ⟨i, j⟩ ⟨i', j'⟩; fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> decide)
    (Or.inl ⟨rfl,rfl⟩)
  apply add_two_odds (by simp) b c g hb hi hd
  · intro v hv
    obtain ⟨u, hu⟩ := hgu 1 (by decide) (by decide) v hv
    exact hplus u hu
  · intro v hv
    obtain ⟨u, hu⟩ := hgu (-1) (by decide) (by decide) v hv
    exact hminus u hu

#print axioms add_two_odds
#print axioms triple_long
end GDLConstruction
