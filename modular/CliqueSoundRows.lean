import CliqueSoundFacts
import CliqueGraph

namespace Mod330.CliqueSound
open Finset Differences

private theorem rowAux_ok {A : Finset V} {a : V} (hn : ¬ Collision A) (ha : a ∈ A)
    (xs : List ℕ) {X : Finset V} {m : ℕ} (hm : TracksD m a X) (hX : X ⊆ A.erase a)
    (hnd : xs.Nodup) (hs : ∀ x ∈ xs, x < 330 ∧ (x : V) ∈ A ∧ (x : V) ∉ X) :
    ∃ r, CliqueGraph.rowAux a.val m xs = some r ∧ TracksD r a (X ∪ (points xs).erase a) := by
  induction xs generalizing X m with
  | nil => simpa only [CliqueGraph.rowAux, points_nil, Finset.erase_empty, Finset.union_empty]
      using (show ∃ r, some m = some r ∧ TracksD r a X from ⟨m,rfl,hm⟩)
  | cons x xs ih =>
    obtain ⟨hxlt,hxA,hxf⟩ := hs x (by simp)
    have ht := (List.nodup_cons.mp hnd).2
    have htail := fun y (hy : y ∈ xs) => hs y (List.mem_cons_of_mem _ hy)
    have hxval : (x : V).val = x := ZMod.val_natCast_of_lt hxlt
    by_cases he : x = a.val
    · have he' : (x : V) = a := by rw [he, ZMod.natCast_zmod_val]
      obtain ⟨r,hr,htk⟩ := ih hm hX ht htail
      refine ⟨r, by simpa [CliqueGraph.rowAux, he] using hr, ?_⟩
      simpa only [points_cons, he', Finset.erase_insert_eq_erase] using htk
    · have hxa : (x : V) ≠ a := fun e => he (hxval.symm.trans (congrArg ZMod.val e))
      have h := old_and_fresh_step hn ha hX hxA hxa hxf hm
      rw [hxval] at h
      obtain ⟨r,hr,htk⟩ := ih h.2 (insert_subset (mem_erase.mpr ⟨hxa,hxA⟩) hX) ht (by
        intro y hy
        obtain ⟨hylt,hyA,hyf⟩ := htail y hy
        have hyx := distinct_from_tail hnd hxlt (fun z hz => (htail z hz).1) hy
        exact ⟨hylt,hyA,by simpa [hyx] using hyf⟩)
      refine ⟨r, ?_, ?_⟩
      · simp only [CliqueGraph.rowAux, beq_iff_eq, he, ↓reduceIte, CliqueGraph.step,
          h.1, Bool.false_eq_true, CliqueGraph.rot, CliqueGraph.full] 
        exact hr
      · rw [points_cons, ← union_erase_cons _ _ _ _ hxa]
        exact htk

theorem signedRow_ok {A : Finset V} (hA : Bad A) {a : V} (ha : a ∈ A)
    {xs : List ℕ} (hnd : xs.Nodup) (hbs : ∀ x ∈ xs, x < 330)
    (hmem : ∀ x ∈ xs, (x : V) ∈ A) :
    ∃ r, CliqueGraph.signedRow a.val xs = some r ∧ TracksD r a ((points xs).erase a) := by
  simpa only [CliqueGraph.signedRow, Finset.empty_union] using
    rowAux_ok hA.2.2.2.2 ha xs (tracksD_empty a) (empty_subset _) hnd
      (fun x hx => ⟨hbs x hx,hmem x hx,notMem_empty _⟩)

theorem legalNine_ok {A : Finset V} (hA : Bad A)
    {xs : List ℕ} (hnd : xs.Nodup) (hbs : ∀ x ∈ xs, x < 330)
    (hmem : ∀ x ∈ xs, (x : V) ∈ A) : CliqueGraph.legalNine xs = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨r,hr,_⟩ := signedRow_ok hA (hmem x hx) hnd hbs hmem
  rw [ZMod.val_natCast_of_lt (hbs x hx)] at hr
  simp [hr]

#print axioms signedRow_ok
#print axioms legalNine_ok
end Mod330.CliqueSound
