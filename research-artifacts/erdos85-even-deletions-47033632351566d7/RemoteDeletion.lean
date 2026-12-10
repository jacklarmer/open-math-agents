import OMAReductions.R_Erdos85_erdos_85_R1

/-! Matched-neighbor selection, uniqueness of common neighbors, and induced
graph relabeling are reused from @desenyon's first Erdős 85 reduction.
The two-center deletion theorem is an extension of that construction. -/
namespace Erdos85Remote
open SimpleGraph Filter Finset OMA.R_Erdos85_erdos_85_R1
open scoped Classical

/-- The two centers have no path of length at most three. -/
def Separated {V : Type*} (G : SimpleGraph V) (v w : V) : Prop :=
  v ≠ w ∧ ¬ G.Adj v w ∧ (∀ x, G.Adj v x → ¬ G.Adj x w) ∧
    ∀ a x, G.Adj v a → G.Adj a x → ¬ G.Adj x w

/-- Removing both centers and an even selection of matched neighbors of the
first center costs each remaining vertex at most one incident edge. -/
theorem remote_delete {M n d k : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (hg : d+1 ≤ G.minDegree) (hn : 0 < n)
    (hM : M = n+2*k+2) (v w : Fin M) (hdist : Separated G v w)
    (hk : 2*k ≤ G.degree v) : d < Erdos85.f n := by
  classical
  rcases hdist with ⟨hvw, hnedge, htwo, hthree⟩
  have matching : ∀ x ∈ G.neighborFinset v, ∀ a ∈ G.neighborFinset v,
      ∀ b ∈ G.neighborFinset v, G.Adj x a → G.Adj x b → a = b := by
    intro x hx a ha b hb hxa hxb
    exact unique_common G hG ((G.mem_neighborFinset _ _).mp hx).ne
      ((G.mem_neighborFinset _ _).mp ha) hxa ((G.mem_neighborFinset _ _).mp hb) hxb
  obtain ⟨S,hS,hcard,hcut⟩ := even_selection G (G.neighborFinset v) matching k
    (by simpa using hk)
  have adjacent {y} (hy : y ∈ S) : G.Adj v y := (G.mem_neighborFinset _ _).mp (hS hy)
  let D := insert w (insert v S)
  let R := univ \ D
  have hvS : v ∉ S := fun h => G.irrefl (adjacent h)
  have hwS : w ∉ S := fun h => hnedge (adjacent h)
  have hD : D.card = 2*k+2 := by simp [D,hvw.symm,hwS,hvS,hcard]
  have hR : R.card = n := by simp [R,Finset.card_sdiff_of_subset,hD,hM]
  apply realize_induced G hG R hn hR
  intro x hx
  have hxD := (mem_sdiff.mp hx).2
  have hxv : x ≠ v := fun heq => hxD (heq ▸ mem_insert_of_mem (mem_insert_self ..))
  have hxS : x ∉ S := fun h => hxD (mem_insert_of_mem (mem_insert_of_mem h))
  let A := G.neighborFinset x
  have hSingle : (A ∩ D).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hxa,haD⟩ := mem_inter.mp ha
    obtain ⟨hxb,hbD⟩ := mem_inter.mp hb
    have ea : G.Adj x a := (G.mem_neighborFinset _ _).mp hxa
    have eb : G.Adj x b := (G.mem_neighborFinset _ _).mp hxb
    have side {y} (hy : y ∈ S) (exy : G.Adj x y) : ¬ G.Adj x v := by
      intro exv
      exact hcut x ((G.mem_neighborFinset _ _).mpr exv.symm) hxS y hy exy
    rcases mem_insert.mp haD with rfl | haD
    · rcases mem_insert.mp hbD with rfl | hbD
      · rfl
      · rcases mem_insert.mp hbD with rfl | hbS
        · exact (htwo x eb.symm ea).elim
        · exact (hthree _ _ (adjacent hbS) eb.symm ea).elim
    · rcases mem_insert.mp haD with rfl | haS
      · rcases mem_insert.mp hbD with rfl | hbD
        · exact (htwo x ea.symm eb).elim
        · rcases mem_insert.mp hbD with rfl | hbS
          · rfl
          · exact (side hbS eb ea).elim
      · rcases mem_insert.mp hbD with rfl | hbD
        · exact (hthree _ _ (adjacent haS) ea.symm eb).elim
        · rcases mem_insert.mp hbD with rfl | hbS
          · exact (side haS ea eb).elim
          · exact unique_common G hG hxv.symm (adjacent haS) ea (adjacent hbS) eb
  have parts : A.card = (A ∩ R).card + (A ∩ D).card := by
    have eqR : A ∩ R = A \ D := by ext; simp [R]
    rw [eqR,card_sdiff_add_card_inter]
  have hmin : d+1 ≤ A.card := hg.trans (G.minDegree_le_degree x)
  change d ≤ (A ∩ R).card
  omega

/-- Thus a failure in the full allowed even interval forces every vertex pair
of every extremal witness to be joined by a walk of length at most three. -/
theorem short_walk_obstruction {M n d : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (hg : d+1 ≤ G.minDegree) (hn : 0 < n)
    (hlt : n < M) (hnear : M ≤ n+d+2) (heven : Even (M-n))
    (hmiss : Erdos85.f n ≤ d) : ∀ v w, ¬ Separated G v w := by
  rintro v w hdist
  obtain ⟨t,ht⟩ := heven
  let k := t-1
  have hM : M = n+2*k+2 := by dsimp only [k]; omega
  have hk : 2*k ≤ G.degree v := by
    have hmin := hg.trans (G.minDegree_le_degree v)
    omega
  exact hmiss.not_gt (remote_delete G hG hg hn hM v w hdist hk)

end Erdos85Remote

#print axioms Erdos85Remote.remote_delete
#print axioms Erdos85Remote.short_walk_obstruction
