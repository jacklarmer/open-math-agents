import Mathlib.Data.Fintype.EquivFin

/-! # Residue permutations in consecutive blocks of an AP transversal

The block and enumeration hypotheses are supplied by
`ProgressionReflection.block_enumeration` in `Reflection.lean`.
-/

namespace ProgressionReflection

private theorem offset_for_residue (b : ℕ) {d r : ℕ} (hr : r < d) :
    ∃ c < d, (b+c)%d = r := by
  have hb := Nat.mod_lt b (show 0 < d by omega)
  by_cases h : b%d ≤ r
  · refine ⟨r-b%d, by omega, ?_⟩
    rw [← Nat.mod_add_mod, show b%d+(r-b%d)=r by omega, Nat.mod_eq_of_lt hr]
  · refine ⟨r+d-b%d, by omega, ?_⟩
    rw [← Nat.mod_add_mod, show b%d+(r+d-b%d)=r+d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hr]

/-- The d holes in every run of d consecutive blocks occupy all d residue
classes, each exactly once. -/
theorem block_window_permutation {m k N : ℕ} {H : Finset ℕ} {x : Fin m → ℕ}
    (hk : 0 < k) (hN : m*k ≤ N)
    (hit : ∀ a d : ℕ, 0 < a → 0 < d → a + (k-1)*d ≤ N →
      ∃ j < k, a + j*d ∈ H)
    (blocks : ∀ i, i.val*k < x i ∧ x i ≤ (i.val+1)*k)
    (cover : ∀ z ∈ H, ∃ i, x i = z) (t d : ℕ) (hd : 0 < d) (ht : t+d ≤ m) :
    Function.Bijective (fun y : Fin d =>
      (⟨x ⟨t+y.val,by omega⟩ % d, Nat.mod_lt _ hd⟩ : Fin d)) := by
  let f (y : Fin d) : Fin d := ⟨x ⟨t+y.val,by omega⟩ % d, Nat.mod_lt _ hd⟩
  change Function.Bijective f
  have hdk : (k-1)*d + d = d*k := by
    calc
      _ = (k-1+1)*d := by rw [Nat.add_mul, Nat.one_mul]
      _ = d*k := by rw [Nat.sub_add_cancel hk, Nat.mul_comm]
  have bound := Nat.mul_le_mul_right k ht
  rw [Nat.add_mul] at bound
  have onto : Function.Surjective f := by
    intro r
    obtain ⟨c,hc,hr⟩ := offset_for_residue (t*k+1) r.isLt
    obtain ⟨j,hj,hmem⟩ := hit (t*k+1+c) d (by omega) hd (by omega)
    obtain ⟨i,hi⟩ := cover _ hmem
    have hl : t ≤ i.val := by
      by_contra h
      have hmul := Nat.mul_le_mul_right k (show i.val+1 ≤ t by omega)
      have hx := (blocks i).2
      omega
    have hu : i.val < t+d := by
      by_contra h
      have hmul := Nat.mul_le_mul_right k (show t+d ≤ i.val by omega)
      rw [Nat.add_mul] at hmul
      have hx := (blocks i).1
      have hjmul := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
      omega
    let y : Fin d := ⟨i.val-t,by omega⟩
    refine ⟨y, Fin.ext ?_⟩
    have he : (⟨t+y.val,by omega⟩ : Fin m) = i := Fin.ext (by dsimp [y]; omega)
    change x ⟨t+y.val,by omega⟩ % d = r.val
    rw [he, hi, Nat.add_mul_mod_self_right]
    exact hr
  exact ⟨Finite.injective_iff_surjective.mpr onto, onto⟩

#print axioms block_window_permutation

/-- In a finite word where every d-letter window is a permutation of the
alphabet, equality of letters is exactly congruence of their indices mod d. -/
theorem eq_iff_index_mod_of_windows {α : Type*} {m d : ℕ} (hd : 0 < d)
    (hm : d ≤ m) (f : Fin m → α)
    (win : ∀ t (ht : t+d ≤ m),
      Function.Bijective (fun y : Fin d => f ⟨t+y.val,by omega⟩)) (i j : Fin m) :
    f i = f j ↔ i.val % d = j.val % d := by
  have period (t : ℕ) (ht : t+d < m) :
      f ⟨t,by omega⟩ = f ⟨t+d,ht⟩ := by
    obtain ⟨y,hy⟩ := (win t (by omega)).2 (f ⟨t+d,ht⟩)
    change f ⟨t+y.val,by omega⟩ = f ⟨t+d,ht⟩ at hy
    by_cases h : y.val = 0
    · simpa only [h, Nat.add_zero] using hy
    · let v : Fin d := ⟨y.val-1,by omega⟩
      let w : Fin d := ⟨d-1,by omega⟩
      have hv : t+1+v.val=t+y.val := by dsimp [v]; omega
      have hw : t+1+w.val=t+d := by dsimp [w]; omega
      have eqvw : v = w := by
        apply (win (t+1) (by omega)).1
        change f ⟨t+1+v.val,by omega⟩ = f ⟨t+1+w.val,by omega⟩
        simpa only [hv,hw] using hy
      have := congrArg Fin.val eqvw
      dsimp [v,w] at this
      omega
  have reduce (t : ℕ) (ht : t < m) :
      f ⟨t,ht⟩ = f ⟨t%d,(Nat.mod_lt _ hd).trans_le hm⟩ := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases htd : t < d
      · simp only [Nat.mod_eq_of_lt htd]
      · have hdt : t-d+d=t := by omega
        have hmod : (t-d)%d = t%d := by
          calc
            _ = (t-d+d)%d := (Nat.add_mod_right _ _).symm
            _ = _ := by rw [hdt]
        have hprev := ih (t-d) (by omega) (by omega)
        have hp := period (t-d) (by omega)
        simp only [hdt] at hp
        simpa only [hmod] using hp.symm.trans hprev
  have ri := reduce i.val i.isLt
  have rj := reduce j.val j.isLt
  constructor
  · intro h
    let a : Fin d := ⟨i.val%d,Nat.mod_lt _ hd⟩
    let b : Fin d := ⟨j.val%d,Nat.mod_lt _ hd⟩
    have hab : a = b := by
      apply (win 0 (by omega)).1
      simpa [a,b] using ri.symm.trans (h.trans rj)
    exact congrArg Fin.val hab
  · intro h
    rw [ri, rj]
    exact congrArg f (Fin.ext h)

#print axioms eq_iff_index_mod_of_windows

/-- For every denominator d≤m the sorted holes preserve and reflect
congruence of block indices modulo d. -/
theorem transversal_modular_pattern {m k N : ℕ} {H : Finset ℕ} {x : Fin m → ℕ}
    (hk : 0 < k) (hN : m*k ≤ N)
    (hit : ∀ a d : ℕ, 0 < a → 0 < d → a + (k-1)*d ≤ N →
      ∃ j < k, a + j*d ∈ H)
    (blocks : ∀ i, i.val*k < x i ∧ x i ≤ (i.val+1)*k)
    (cover : ∀ z ∈ H, ∃ i, x i = z) {d : ℕ} (hd : 0 < d) (hm : d ≤ m) (i j : Fin m) :
    x i % d = x j % d ↔ i.val % d = j.val % d := by
  let f (u : Fin m) : Fin d := ⟨x u % d, Nat.mod_lt _ hd⟩
  have equiv := eq_iff_index_mod_of_windows hd hm f
    (fun t ht => block_window_permutation hk hN hit blocks cover t d hd ht) i j
  exact ⟨fun h => equiv.mp (Fin.ext h), fun h => congrArg Fin.val (equiv.mpr h)⟩

#print axioms transversal_modular_pattern

end ProgressionReflection
