import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.ModEq

/-! # From monotone deficits and congruence permutations to AP transversals

All indices in this file start at zero. The arithmetic progressions are in
the interval [1,N] and have strictly positive common difference.
-/

namespace ProgressionReflection

/-- An element of the residue class of a in [a,a+kd) is in the progression. -/
private theorem mem_progression {a d k z : ℕ}
    (hmod : z ≡ a [MOD d]) (ha : a ≤ z) (hz : z < a+k*d) :
    ∃ j < k, a+j*d=z := by
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' ha).mp hmod.symm
  rw [Nat.mul_comm d j] at hj
  refine ⟨j, ?_, by omega⟩
  by_contra h
  have hmul := Nat.mul_le_mul_right d (show k ≤ j by omega)
  omega

/-- If every residue window is a permutation, every residue class is present
in the last d positions. -/
private theorem last_residue {m d : ℕ} (hd : 0 < d) (hm : d ≤ m)
    (x : Fin m → ℕ) (equiv : ∀ i j, x i % d = x j % d ↔ i.val%d=j.val%d)
    (a : ℕ) : ∃ i : Fin m, m-i.val ≤ d ∧ x i ≡ a [MOD d] := by
  let idx (y : Fin d) : Fin m := ⟨m-d+y.val,by omega⟩
  let f (y : Fin d) : Fin d := ⟨x (idx y)%d,Nat.mod_lt _ hd⟩
  have hinj : Function.Injective f := by
    intro u v h
    have hz : x (idx u)%d = x (idx v)%d := congrArg Fin.val h
    have hm' := (equiv _ _).mp hz
    have hcancel := Nat.ModEq.add_left_cancel' (m-d)
      (show (m-d)+u.val ≡ (m-d)+v.val [MOD d] from hm')
    change u.val%d=v.val%d at hcancel
    apply Fin.ext
    simpa only [Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] using hcancel
  obtain ⟨u,hu⟩ := (Finite.injective_iff_surjective.mp hinj)
    (⟨a%d,Nat.mod_lt _ hd⟩ : Fin d)
  exact ⟨idx u, by dsimp [idx]; omega, congrArg Fin.val hu⟩

/-- Bounds on the first, last, and consecutive representatives of each
residue class suffice to hit all progressions with that difference. -/
theorem hit_fixed_difference {m k N d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hm : d ≤ m) (x : Fin m → ℕ)
    (head : ∀ i, x i ≤ (i.val+1)*k)
    (tail : ∀ i, N < x i+(m-i.val)*k)
    (lip : ∀ i j : Fin m, i ≤ j → x j ≤ x i+(j.val-i.val)*k)
    (equiv : ∀ i j, x i%d=x j%d ↔ i.val%d=j.val%d)
    (a : ℕ) (ha : 0 < a) (hend : a+(k-1)*d ≤ N) :
    ∃ i : Fin m, ∃ j < k, a+j*d=x i := by
  by_contra h
  have before (i : Fin m) (hr : x i ≡ a [MOD d])
      (bound : x i < a+k*d) : x i < a := by
    by_contra! hn
    exact h ⟨i,mem_progression hr hn bound⟩
  have small (t : ℕ) (ht : t < m) (hr : x ⟨t,ht⟩ ≡ a [MOD d]) :
      x ⟨t,ht⟩ < a := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      apply before _ hr
      by_cases htd : t < d
      · have mul := Nat.mul_le_mul_right k (show t+1 ≤ d by omega)
        have head' := head ⟨t,ht⟩
        change x ⟨t,ht⟩ ≤ (t+1)*k at head'
        rw [Nat.mul_comm k d]
        omega
      · let p : Fin m := ⟨t-d,by omega⟩
        let i : Fin m := ⟨t,ht⟩
        have add : t-d+d=t := by omega
        have residue : p.val%d=i.val%d := by
          change (t-d)%d=t%d
          calc
            _ = (t-d+d)%d := (Nat.add_mod_right _ _).symm
            _ = t%d := by rw [add]
        have rprev : x p ≡ a [MOD d] := ((equiv p i).mpr residue).trans hr
        have hp : x p < a := ih (t-d) (by omega) p.isLt rprev
        have gap := lip p i (show p ≤ i from Nat.sub_le _ _)
        have delta : i.val-p.val=d := by dsimp [p,i]; omega
        rw [delta,Nat.mul_comm d k] at gap
        change x i < a+k*d
        omega
  obtain ⟨i,hidx,hr⟩ := last_residue hd hm x equiv a
  have hnext := hr.add_le_of_lt (small i.val i.isLt hr)
  have mul := Nat.mul_le_mul_right k hidx
  have hlast := tail i
  have hdk : (k-1)*d+d = d*k := by
    calc
      _ = (k-1+1)*d := by rw [Nat.add_mul,Nat.one_mul]
      _ = d*k := by rw [Nat.sub_add_cancel hk,Nat.mul_comm]
  omega

/-- Monotone bounded deficits and preservation and reflection of the residue
classes for d≤m imply that every positive-step k-term progression in [1,N]
meets the listed holes. -/
theorem hit_of_deficits_and_residues {m k N s : ℕ} (hk : 0 < k)
    (hN : N ≤ (m+1)*(k-1)) (hwidth : N+s=(m+1)*k)
    (x deficit : Fin m → ℕ)
    (pos : ∀ i, x i + deficit i = (i.val+1)*k)
    (inc : Monotone deficit) (width : ∀ i, deficit i < s)
    (equiv : ∀ d, 0 < d → d ≤ m → ∀ i j, x i%d=x j%d ↔ i.val%d=j.val%d)
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (hend : a+(k-1)*d ≤ N) :
    ∃ i : Fin m, ∃ j < k, a+j*d=x i := by
  have hm : d ≤ m := by
    by_contra! ht
    have mul := Nat.mul_le_mul_right (k-1) (show m+1 ≤ d by omega)
    rw [Nat.mul_comm d (k-1)] at mul
    omega
  apply hit_fixed_difference hk hd hm x _ _ _ (equiv d hd hm) a ha hend
  · intro i
    have := pos i
    omega
  · intro i
    have h := pos i
    have q : (i.val+1)*k+(m-i.val)*k=(m+1)*k := by
      rw [← Nat.add_mul, show i.val+1+(m-i.val)=m+1 by omega]
    have := width i
    omega
  · intro i j hij
    have hi := pos i
    have hj := pos j
    have hdef := inc hij
    have q : (i.val+1)*k+(j.val-i.val)*k=(j.val+1)*k := by
      rw [← Nat.add_mul, show i.val+1+(j.val-i.val)=j.val+1 by
        have hle : i.val ≤ j.val := hij
        omega]
    omega

#print axioms hit_of_deficits_and_residues

end ProgressionReflection
