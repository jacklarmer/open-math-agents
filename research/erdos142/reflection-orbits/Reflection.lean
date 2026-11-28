import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/-!
# Parity of reflection-invariant arithmetic-progression transversals

If a set of exactly m points hits every length-k progression in [1,N], and
N ≥ mk, its sorted points alternate parity. If it is invariant under reflection
x ↦ N+1−x, then N and m have the same parity. Only steps 1 and 2 are needed.
-/

namespace ProgressionReflection

/-- Every positive-step k-term arithmetic progression in [1,N] hits H. -/
def Hits (k N : ℕ) (H : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → a + (k - 1) * d ≤ N →
    ∃ j < k, a + j * d ∈ H

/-- Each of the first m length-k blocks has one hole. -/
theorem block_enumeration {m k N : ℕ} {H : Finset ℕ} (hk : 0 < k)
    (hN : m*k ≤ N) (hc : H.card = m) (hit : Hits k N H) :
    ∃ x : Fin m → ℕ, StrictMono x ∧
      (∀ i, i.val*k < x i ∧ x i ≤ (i.val+1)*k) ∧
      (∀ z, z ∈ H ↔ ∃ i, x i = z) := by
  classical
  have pick (i : Fin m) : ∃ z : H, i.val*k < z.val ∧ z.val ≤ (i.val+1)*k := by
    have hb := Nat.mul_le_mul_right k (show i.val+1 ≤ m from i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hb
    obtain ⟨j, hj, hz⟩ := hit (i.val*k+1) 1 (by omega) (by decide) (by simp; omega)
    refine ⟨⟨_, hz⟩, ?_, ?_⟩ <;> simp [Nat.add_mul] <;> omega
  choose f hf using pick
  have hmono : StrictMono (fun i => (f i).val) := by
    intro i j hij
    have hbound := Nat.mul_le_mul_right k (show i.val+1 ≤ j.val from hij)
    exact lt_of_le_of_lt ((hf i).2.trans hbound) (hf j).1
  have hfbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨fun _ _ h => hmono.injective (congrArg Subtype.val h), by simpa using hc.symm⟩
  refine ⟨fun i => (f i).val, hmono, hf, ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := hfbij.surjective (⟨z,hz⟩ : H)
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact (f i).property

/-- In two neighboring blocks the two step-2 progressions exhaust the two
parities, forcing the two holes to have opposite parity. -/
theorem adjacent_parity {m k N : ℕ} {H : Finset ℕ} {x : Fin m → ℕ}
    (hk : 0 < k) (hN : m*k ≤ N) (hit : Hits k N H)
    (blocks : ∀ i, i.val*k < x i ∧ x i ≤ (i.val+1)*k)
    (cover : ∀ z ∈ H, ∃ i, x i = z) (t : ℕ) (ht : t+1 < m) :
    x ⟨t, by omega⟩ % 2 ≠ x ⟨t+1,ht⟩ % 2 := by
  have hb := Nat.mul_le_mul_right k (show t+2 ≤ m by omega)
  rw [Nat.add_mul] at hb
  have get (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 2) :
      ∃ z, (z = x ⟨t, by omega⟩ ∨ z = x ⟨t+1,ht⟩) ∧
        z % 2 = (t*k+a) % 2 := by
    obtain ⟨j, hj, hz⟩ := hit (t*k+a) 2 (by omega) (by decide) (by omega)
    obtain ⟨i, hi⟩ := cover _ hz
    have hi' : i.val = t ∨ i.val = t+1 := by
      by_contra! h
      have bounds := blocks i
      by_cases hil : i.val < t
      · have hh := Nat.mul_le_mul_right k (show i.val+1 ≤ t by omega)
        omega
      · have hh := Nat.mul_le_mul_right k (show t+2 ≤ i.val by omega)
        rw [Nat.add_mul] at hh
        omega
    refine ⟨x i, ?_, by omega⟩
    rcases hi' with h | h
    · exact Or.inl (congrArg x (Fin.ext h))
    · exact Or.inr (congrArg x (Fin.ext h))
  obtain ⟨u,hu,hu'⟩ := get 1 (by decide) (by decide)
  obtain ⟨v,hv,hv'⟩ := get 2 (by decide) (by decide)
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> omega

/-- A reflection-invariant list with alternating parities forces the interval
length and the length of the list to have the same parity. -/
theorem parity_of_endpoints {m N : ℕ} (hm : 0 < m) (x : Fin m → ℕ)
    (hadj : ∀ t (ht : t+1 < m), x ⟨t,by omega⟩ % 2 ≠ x ⟨t+1,ht⟩ % 2)
    (ends : x ⟨0,hm⟩ + x ⟨m-1,by omega⟩ = N+1) :
    N % 2 = m % 2 := by
  have step (t : ℕ) (ht : t < m) :
      (x ⟨t,ht⟩ + t) % 2 = x ⟨0,hm⟩ % 2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      have a := ih (by omega)
      have b := hadj t ht
      omega
  have finalStep := step (m-1) (by omega)
  omega

/-- Direct obstruction for sets hitting the arithmetic progressions of the
interval. There is no upper bound on N in the hypotheses. -/
theorem transversal_reflection_parity {m k N : ℕ} {H : Finset ℕ}
    (hm : 0 < m) (hk : 0 < k) (hN : m*k ≤ N) (hc : H.card = m)
    (hit : Hits k N H) (refl : ∀ z ∈ H, N+1-z ∈ H) :
    N % 2 = m % 2 := by
  obtain ⟨x, hmono, blocks, cover⟩ := block_enumeration hk hN hc hit
  have hcvr (z : ℕ) : z ∈ H → ∃ i, x i = z := (cover z).mp
  apply parity_of_endpoints hm x (adjacent_parity hk hN hit blocks hcvr)
  let first : Fin m := ⟨0,hm⟩
  let last : Fin m := ⟨m-1,by omega⟩
  have hx (i : Fin m) : x i ∈ H := (cover _).mpr ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hcvr _ (refl _ (hx first))
  obtain ⟨i,hi⟩ := hcvr _ (refl _ (hx last))
  have lo : x first ≤ x i := hmono.monotone (show first ≤ i from Nat.zero_le _)
  have up : x j ≤ x last := by
    apply hmono.monotone
    change j.val ≤ m - 1
    omega
  have bound := (blocks last).2
  have he : last.val+1 = m := by dsimp [last]; omega
  rw [he] at bound
  change x first + x last = N+1
  omega

#print axioms transversal_reflection_parity

end ProgressionReflection
