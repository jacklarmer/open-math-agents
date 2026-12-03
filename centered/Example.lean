import OMAStatements.S_arxiv_1908_11300

namespace CenteredExample
open OMA.S_arxiv_1908_11300

private abbrev lengths := [4, 11, 11, 11]
private def label (v : Vert lengths) : ℕ :=
  let data := #[#[22,21,19,20], #[18,23,17,24,16,25,13,26,15,27,14],
    #[10,28,9,29,8,30,12,31,11,32,7], #[1,37,5,36,6,35,2,34,3,33,4]]
  (data[v.1.val]!)[v.2.val]! - 1

theorem three_eleven_cycles : HasGDL [4, 11, 11, 11] := by
  have bounded : ∀ v : Vert lengths, label v < 37 := by decide +kernel
  have distinct : ∀ u v : Vert lengths, label u = label v → u = v := by decide +kernel
  have arcs : ∀ u v : Vert lengths,
      (label (next u) : ℤ) - label u = (label (next v) : ℤ) - label v → u = v := by decide +kernel
  have count : Fintype.card (Vert lengths) = 37 := by decide +kernel
  let f : Vert lengths → Fin (Fintype.card (Vert lengths)) :=
    fun v => ⟨label v, by rw [count]; exact bounded v⟩
  have inj : Function.Injective f := fun _ _ h => distinct _ _ (congrArg Fin.val h)
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, by simp⟩
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  intro u v h
  exact arcs u v h

#print axioms three_eleven_cycles
end CenteredExample
