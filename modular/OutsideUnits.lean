import OutsideAffineModel
import Mathlib

namespace Mod330.OutsideAffineModel

private def validCode (table d : ℕ) : Prop :=
  let u := code table d
  u = 0 ∨ Nat.Coprime u 330 ∧ (u*d)%330 = 3

private instance (table d : ℕ) : Decidable (validCode table d) := by
  unfold validCode
  infer_instance

set_option maxRecDepth 4096 in
private theorem tables_valid : ∀ d : Fin 330, d.val%3 = 0 →
    validCode tableLo d.val ∧ validCode tableHi d.val := by decide +kernel

/-- Every nonzero entry is a unit taking its indexed residue to three. -/
theorem code_sound {d : ℕ} (hd : d < 330) (h3 : d%3 = 0) {table : ℕ}
    (ht : table = tableLo ∨ table = tableHi) :
    code table d = 0 ∨ Nat.Coprime (code table d) 330 ∧ (code table d*d)%330 = 3 := by
  have both := tables_valid ⟨d,hd⟩ h3
  rcases ht with rfl | rfl
  · exact both.1
  · exact both.2

#print axioms code_sound
end Mod330.OutsideAffineModel
