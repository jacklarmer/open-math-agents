import Basic

namespace Mod330

/-- A generating set containing zero cannot occupy only one residue class
modulo a nontrivial divisor of 330. -/
theorem not_all_same_mod_of_generation {B : Finset V} {d c : ℕ}
    (hd : 1 < d) (hdvd : d ∣ 330) (h0 : 0 ∈ B)
    (htop : AddSubgroup.closure (B : Set V) = ⊤) :
    ¬ (∀ x ∈ B, x.val % d = c) := by
  intro hB
  have hc : 0 = c := by simpa using hB 0 h0
  let φ := ZMod.castHom hdvd (ZMod d)
  have hker : AddSubgroup.closure (B : Set V) ≤ φ.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change ZMod.castHom hdvd (ZMod d) x = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.mpr ((hB x hx).trans hc.symm)
  rw [htop] at hker
  have h1 := hker (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
  change φ 1 = 0 at h1
  rw [map_one] at h1
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hd, ZMod.val_zero] at hv
  omega

#print axioms not_all_same_mod_of_generation
end Mod330
