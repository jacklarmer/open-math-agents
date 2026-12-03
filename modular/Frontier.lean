import Basic

namespace Mod330

/-- A successful row means that every extension is ruled out. The empty
remaining depth is a complete counterexample and must therefore fail. -/
def exhausted {σ : Type*} (choices : σ → List ℕ) (advance : σ → ℕ → Option σ) :
    ℕ → σ → Bool
  | 0, _ => false
  | n+1, s =>
      (choices s).all fun x =>
        match advance s x with
        | none => true
        | some s' => exhausted choices advance n s'

/-- Soundness for any implementation with a complete one-step extension.
The relation W can carry the fixed bad set and its unenumerated points. -/
theorem exhausted_sound {σ : Type*} (choices : σ → List ℕ)
    (advance : σ → ℕ → Option σ) (W : ℕ → σ → Prop)
    (extend : ∀ n s, W (n+1) s →
      ∃ x ∈ choices s, ∃ s', advance s x = some s' ∧ W n s') :
    ∀ n s, exhausted choices advance n s = true → ¬ W n s := by
  intro n
  induction n with
  | zero => intro s h; simp [exhausted] at h
  | succ n ih =>
    intro s h hw
    obtain ⟨x, hx, s', hstep, hrem⟩ := extend n s hw
    have hit := List.all_eq_true.mp h x hx
    simp only [hstep] at hit
    exact ih s' hit hrem

/-- Collisions in a partial set persist under every extension. -/
theorem Collision.mono {S T : Finset V} (hst : S ⊆ T) (c : Collision S) :
    Collision T := by
  obtain ⟨a, ha, s, hs, t, ht, hst', he⟩ := c
  exact ⟨a, hst ha, s, hs.trans (Finset.erase_subset_erase a hst),
    t, ht.trans (Finset.erase_subset_erase a hst), hst', he⟩

end Mod330
