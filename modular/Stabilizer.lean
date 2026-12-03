import AffineMin

namespace Mod330

/-- A unit preserves the multiples of every divisor of the modulus. -/
theorem unit_mul_mod_zero_iff (g : ℕ) (hg : g ∣ 330) (u : Vˣ) (x : V) :
    ((u : V) * x).val % g = 0 ↔ x.val % g = 0 := by
  have common (n : ℕ) : g ∣ n ↔ g ∣ n.gcd 330 :=
    ⟨fun h => Nat.dvd_gcd h hg, fun h => h.trans (Nat.gcd_dvd_left n 330)⟩
  calc
    _ ↔ g ∣ ((u : V) * x).val := Nat.dvd_iff_mod_eq_zero.symm
    _ ↔ g ∣ ((u : V) * x).val.gcd 330 := common _
    _ ↔ g ∣ x.val.gcd 330 := by rw [gcd_val_unit_mul]
    _ ↔ g ∣ x.val := (common _).symm
    _ ↔ _ := Nat.dvd_iff_mod_eq_zero

/-- The least residue outside the multiples of g is minimal under every unit fixing g. -/
def StableAtFirstNonmultiple (g : ℕ) (A : Finset V) : Prop :=
  ∀ x ∈ A, x.val % g ≠ 0 →
    (∀ y ∈ A, y.val % g ≠ 0 → x.val ≤ y.val) →
    ∀ v : Vˣ, (v : V) * (g : V) = (g : V) → x.val ≤ ((v : V)*x).val

private theorem scaled_mem {A : Finset V} (u : Vˣ) {x : V} (hx : x ∈ A) :
    (u : V)*x ∈ A.map (affineEquiv u 0).toEmbedding :=
  Finset.mem_map.mpr ⟨x, hx, by simp [affineEquiv]⟩

/-- Choose the minimum over the whole stabilizer orbit, not merely the least point
of the original set. Composing two stabilizer units is again an admissible choice. -/
theorem exists_stabilizing_unit (A : Finset V) (g : ℕ) (hg : g ∣ 330) :
    ∃ u : Vˣ, (u : V)*(g : V) = (g : V) ∧
      StableAtFirstNonmultiple g (A.map (affineEquiv u 0).toEmbedding) := by
  classical
  by_cases hnon : ∃ x ∈ A, x.val % g ≠ 0
  · let P (n : ℕ) : Prop := ∃ (u : Vˣ) (x : V), (u : V)*(g : V) = (g : V) ∧
      x ∈ A ∧ x.val % g ≠ 0 ∧ ((u : V)*x).val = n
    obtain ⟨x₀, hx₀, hn₀⟩ := hnon
    have existsP : ∃ n, P n := ⟨x₀.val, 1, x₀, by simp, hx₀, hn₀, by simp⟩
    obtain ⟨u, z, hfix, hz, hzn, hm⟩ := Nat.find_spec existsP
    refine ⟨u, hfix, ?_⟩
    intro x hx hxn hleast v hv
    have lower := hleast ((u : V)*z) (scaled_mem u hz) (fun h => hzn ((unit_mul_mod_zero_iff g hg u z).mp h))
    rw [hm] at lower
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hx
    have hxa : x = (u : V)*a := by simpa [affineEquiv] using he.symm
    have han : a.val % g ≠ 0 :=
      fun h => hxn (hxa ▸ (unit_mul_mod_zero_iff g hg u a).mpr h)
    have newP : P ((v : V)*x).val := by
      refine ⟨v * u, a, ?_, ha, han, ?_⟩
      · simpa only [Units.val_mul, mul_assoc, hfix] using hv
      · rw [hxa, Units.val_mul, mul_assoc]
    exact lower.trans (Nat.find_min' existsP newP)
  · refine ⟨1, by simp, ?_⟩
    intro x hx hxn
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hx
    have hxa : a = x := by simpa [affineEquiv] using he
    exact (hnon ⟨a, ha, hxa ▸ hxn⟩).elim

/-- The stabilizer choice preserves the existing parity and minimum-gcd conditions. -/
theorem stabilize_normalized_bad {g : ℕ} {A : Finset V} (hg : g ∣ 330) (hA : Bad A)
    (he : (A.filter fun x => x.val % 2 = 0).card ≤ 4) (hgA : (g : V) ∈ A)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      (g : V) ∈ B ∧ (∀ x ∈ B, x.val % 2 = 1 → g ≤ x.val.gcd 330) ∧
      StableAtFirstNonmultiple g B := by
  obtain ⟨u, hfix, stable⟩ := exists_stabilizing_unit A g hg
  refine ⟨_, bad_affine hA u hA.2.1, ?_, hfix ▸ scaled_mem u hgA, ?_, stable⟩
  · rw [Finset.filter_map, Finset.card_map]
    convert he using 1
    congr 1
    ext x
    simp [affineEquiv, unit_mul_mod_zero_iff 2 (by decide) u]
  · intro x hx ho
    obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp hx
    have hxa : x = (u : V)*a := by simpa [affineEquiv] using heq.symm
    rw [hxa, gcd_val_unit_mul]
    apply hmin a ha
    have hodd : a.val % 2 ≠ 0 := by
      intro h
      have := (unit_mul_mod_zero_iff 2 (by decide) u a).mpr h
      rw [← hxa] at this
      omega
    omega

#print axioms unit_mul_mod_zero_iff
#print axioms exists_stabilizing_unit
#print axioms stabilize_normalized_bad
end Mod330
