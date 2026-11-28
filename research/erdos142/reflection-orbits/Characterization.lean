import Reflection
import Window
import Converse
import Mathlib.Order.Fin.Basic

/-! # The exact finite transversal characterization

For sets of m holes in [1,N], with mk ≤ N ≤ (m+1)(k−1), hitting all
k-term progressions is equivalent to the monotone-deficit and modular
conditions. The latter are suitable for finite enumeration.
-/

namespace ProgressionReflection

private theorem deficit_conditions {m k N s : ℕ} {H : Finset ℕ} (hm : 0 < m)
    (hk : 0 < k) (hN : m*k ≤ N) (hwidth : N+s=(m+1)*k)
    (hit : Hits k N H) (x : Fin m → ℕ) (hmono : StrictMono x)
    (blocks : ∀ i, i.val*k < x i ∧ x i ≤ (i.val+1)*k)
    (cover : ∀ z ∈ H, ∃ i, x i=z) :
    ∃ deficit : Fin m → ℕ, (∀ i, x i+deficit i=(i.val+1)*k) ∧
      Monotone deficit ∧ (∀ i, deficit i < s) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let defic (i : Fin (n+1)) := (i.val+1)*k-x i
  have pos (i : Fin (n+1)) : x i+defic i=(i.val+1)*k := by
    have := (blocks i).2
    dsimp [defic]
    omega
  have bound (i : Fin (n+1)) : x i ≤ N :=
    (blocks i).2.trans <| (Nat.mul_le_mul_right k i.isLt).trans hN
  have inc : Monotone defic := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have gap : x i.succ ≤ x i.castSucc+k := by
      by_contra! h
      have hb := bound i.succ
      obtain ⟨u,hu,hh⟩ := hit (x i.castSucc+1) 1 (by omega) (by decide) (by simp; omega)
      obtain ⟨j,hj⟩ := cover _ hh
      simp only [Nat.mul_one] at hj
      by_cases hle : j ≤ i.castSucc
      · have := hmono.monotone hle
        omega
      · have hge : i.succ ≤ j := by
          change ¬j.val ≤ i.val at hle
          change i.val+1 ≤ j.val
          omega
        have := hmono.monotone hge
        omega
    have h1 := pos i.castSucc
    have h2 := pos i.succ
    change x i.castSucc+defic i.castSucc=(i.val+1)*k at h1
    change x i.succ+defic i.succ=(i.val+1+1)*k at h2
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  refine ⟨defic,pos,inc,?_⟩
  intro i
  let last := Fin.last n
  have tail : N < x last+k := by
    by_contra! h
    obtain ⟨u,hu,hh⟩ := hit (x last+1) 1 (by omega) (by decide) (by simp; omega)
    obtain ⟨j,hj⟩ := cover _ hh
    have := hmono.monotone (Fin.le_last j)
    change x j ≤ x last at this
    simp only [Nat.mul_one] at hj
    omega
  have hp := pos last
  change x last+defic last=(n+1)*k at hp
  have hi : defic i ≤ defic last := inc (Fin.le_last i)
  change N+s=(n+1+1)*k at hwidth
  rw [Nat.add_mul, Nat.one_mul] at hwidth
  omega

/-- Complete iff for m-element sets in the finite strip. Ranges and widths
are written without natural-number truncations. -/
theorem hitting_iff_deficits_and_residues {m k N s : ℕ} {H : Finset ℕ}
    (hm : 0 < m) (hk : 0 < k) (hN : m*k ≤ N) (hu : N ≤ (m+1)*(k-1))
    (hwidth : N+s=(m+1)*k) (hc : H.card=m) :
    Hits k N H ↔ ∃ x deficit : Fin m → ℕ,
      (∀ z, z ∈ H ↔ ∃ i, x i=z) ∧
      (∀ i, x i+deficit i=(i.val+1)*k) ∧ Monotone deficit ∧
      (∀ i, deficit i < s) ∧
      (∀ d, 0 < d → d ≤ m → ∀ i j, x i%d=x j%d ↔ i.val%d=j.val%d) := by
  constructor
  · intro hit
    obtain ⟨x,hmono,blocks,cover⟩ := block_enumeration hk hN hc hit
    have cover' (z : ℕ) : z ∈ H → ∃ i, x i=z := (cover z).mp
    obtain ⟨deficit,pos,inc,width⟩ := deficit_conditions hm hk hN hwidth hit x hmono blocks cover'
    exact ⟨x, deficit, cover, pos, inc, width,
      fun d hd hd' i j => transversal_modular_pattern hk hN hit blocks cover' hd hd' i j⟩
  · rintro ⟨x,deficit,cover,pos,inc,width,equiv⟩ a d ha hd hend
    obtain ⟨i,j,hj,hx⟩ := hit_of_deficits_and_residues hk hu hwidth x deficit pos inc width
      equiv a d ha hd hend
    exact ⟨j,hj,(cover _).mpr ⟨i,hx.symm⟩⟩

#print axioms hitting_iff_deficits_and_residues

end ProgressionReflection
