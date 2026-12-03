import OutsideUnits
import Coverage

namespace Mod330.OutsideAffineModel

private theorem val_action (u y t : ℕ) (hy : y < 330) (ht : t < 330) :
    ((u : V)*((y : V)-(t : V))).val = (u*((y+330-t)%330))%330 := by
  rw [ZMod.val_mul, ZMod.val_natCast, ← raw_sub_val,
    ZMod.val_natCast_of_lt hy, ZMod.val_natCast_of_lt ht, Nat.mod_mul_mod]

/-- Each table entry either skips an unavailable normalization or carries an
actual unit sending the selected difference to three. -/
private theorem testUnit_of_min {A : Finset V} (b : V) {child : Bool} {bound t s u : ℕ}
    {xs : List ℕ} (hle : bound ≤ b.val) (bounds : ∀ n ∈ xs, n < 330)
    (mem : ∀ n ∈ xs, (n : V) ∈ A) (ht : t ∈ xs) (hs : s ∈ xs)
    (ht2 : t%2 = 0) (hco : child = true → t%3 = 0)
    (hu : u = 0 ∨ Nat.Coprime u 330 ∧ (u*((s+330-t)%330))%330 = 3)
    (canonical : ∀ (t s y : V) (u : Vˣ), t ∈ A → t.val%2 = 0 →
      (child = true → t.val%3 = 0) → s ∈ A → (u : V)*(s-t) = 3 →
      y ∈ A → ((u : V)*(y-t)).val%3 ≠ 0 → b.val ≤ ((u : V)*(y-t)).val) :
    testUnit bound t u xs = true := by
  rcases hu with rfl | ⟨hcop,hthree⟩
  · simp [testUnit]
  obtain ⟨unit,hunit⟩ := (ZMod.isUnit_iff_coprime u 330).2 hcop
  have hg : (unit : V)*((s : V)-(t : V)) = 3 := by
    apply ZMod.val_injective 330
    rw [hunit,val_action u s t (bounds s hs) (bounds t ht),hthree]
    rfl
  rw [testUnit,Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro y hy
  let z := (u*((y+330-t)%330))%330
  change (z%3 == 0 || decide (bound ≤ z)) = true
  by_cases hz : z%3 = 0
  · simp [hz]
  have eqz : ((unit : V)*((y : V)-(t : V))).val = z := by
    rw [hunit]
    exact val_action u y t (bounds y hy) (bounds t ht)
  have le := canonical (t:V) (s:V) (y:V) unit (mem t ht)
    (by simpa only [ZMod.val_natCast_of_lt (bounds t ht)] using ht2)
    (by simpa only [ZMod.val_natCast_of_lt (bounds t ht)] using hco)
    (mem s hs) hg (mem y hy) (by simpa only [eqz] using hz)
  have hb := hle.trans (eqz ▸ le)
  simp [hb]

/-- Any covered prefix of a canonically chosen bad set passes the actual
affine-minimum guard in both the unrestricted and child-preserving modes. -/
theorem good_of_min {A : Finset V} (b : V) {child : Bool} {bound : ℕ} {xs : List ℕ}
    (hle : bound ≤ b.val) (bounds : ∀ n ∈ xs, n < 330)
    (mem : ∀ n ∈ xs, (n : V) ∈ A)
    (canonical : ∀ (t s y : V) (u : Vˣ), t ∈ A → t.val%2 = 0 →
      (child = true → t.val%3 = 0) → s ∈ A → (u : V)*(s-t) = 3 →
      y ∈ A → ((u : V)*(y-t)).val%3 ≠ 0 → b.val ≤ ((u : V)*(y-t)).val) :
    good child bound xs = true := by
  apply List.all_eq_true.mpr
  intro t ht
  by_cases ht2 : t%2 = 0
  · by_cases hco : child = true → t%3 = 0
    · rw [Bool.or_eq_true]
      right
      apply List.all_eq_true.mpr
      intro s hs
      let d := (s+330-t)%330
      by_cases hd : d%3 = 0
      · rw [testPair,Bool.or_eq_true]
        right
        rw [Bool.and_eq_true]
        have ok (table : ℕ) (h : table = tableLo ∨ table = tableHi) :
            testUnit bound t (code table d) xs = true :=
          testUnit_of_min b hle bounds mem ht hs ht2 hco
            (code_sound (Nat.mod_lt _ (by decide : 0 < 330)) hd h) canonical
        exact ⟨ok _ (Or.inl rfl),ok _ (Or.inr rfl)⟩
      · change (d%3 != 0 || _) = true
        simp [hd]
    · push Not at hco
      simp [hco.1,hco.2]
  · have hodd : t%2 = 1 := by omega
    simp [hodd]

#print axioms good_of_min
end Mod330.OutsideAffineModel
