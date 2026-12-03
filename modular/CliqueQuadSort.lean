import CliqueSoundFacts

namespace Mod330.CliqueGraph
open Finset CliqueSound

/-- Sort the four omitted residues by their canonical representatives. -/
theorem sorted_outsiders {xs : List ℕ} {A : Finset V} (ha : Bad A)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ [a,b,c,d].Nodup ∧
      ∀ x ∈ [a,b,c,d], x < 330 ∧ (x:V) ∈ A \ points xs := by
  let T := A \ points xs
  let N := T.image ZMod.val
  have hcard : N.card = 4 := by
    rw [show N.card = T.card from card_image_of_injective _ (ZMod.val_injective 330),
      show T.card = A.card - (points xs).card from card_sdiff_of_subset hsub,ha.1,hw]
  obtain ⟨a,b,c,d,he⟩ := List.length_eq_four.mp (N.length_sort (· ≤ ·) |>.trans hcard)
  have hs := N.sortedLT_sort
  simp [he,List.sortedLT_iff_pairwise] at hs
  refine ⟨a,b,c,d,by omega,by omega,by omega,he ▸ N.sort_nodup (· ≤ ·),?_⟩
  intro x hx
  have hsort : x ∈ N.sort := he ▸ hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ((N.mem_sort (· ≤ ·)).mp hsort)
  exact ⟨v.val_lt,by simpa only [ZMod.natCast_zmod_val] using hv⟩

end Mod330.CliqueGraph
