import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.SplitIfs

/-! The power-of-two part of MathOverflow 498438, at degree 5 and threshold 4.
    https://mathoverflow.net/questions/498438/extremal-regular-bipartite-directed-graph
    Left and right endpoints of each edge are indexed from 0 through 15. -/

namespace MO498438

abbrev Vertex := Fin 32
abbrev Pos := Fin 16 × Fin 16

def left (p : Pos) : Vertex := ⟨p.1.val, by omega⟩
def right (p : Pos) : Vertex := ⟨16 + p.2.val, by omega⟩

def isEdge (p : Pos) : Bool :=
  let i := p.1.val
  let j := p.2.val
  if (i = 5 ∧ j = 15) ∨ (i = 15 ∧ j = 4) then true
  else if (i = 5 ∧ j = 4) ∨ (i = 15 ∧ j = 15) then false
  else (i < 6 ∧ j < 6 ∧ i ≠ j) ∨
    (6 ≤ i ∧ 6 ≤ j ∧ (j + 10 - i) % 10 < 5)

def edges : Finset Pos := Finset.univ.filter (fun p => isEdge p = true)

def head (o : Pos → Bool) (p : Pos) : Vertex := if o p then right p else left p

def indeg (o : Pos → Bool) (v : Vertex) : ℕ :=
  ∑ p ∈ edges, if head o p = v then 1 else 0

def good (o : Pos → Bool) : Finset Vertex := Finset.univ.filter (fun v => 4 ≤ indeg o v)

def firstBlock : Finset Vertex :=
  Finset.univ.filter (fun v => v.val < 6 ∨ (16 ≤ v.val ∧ v.val < 22))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem edge_count : edges.card = 80 := by decide +kernel

theorem five_regular : ∀ v : Vertex,
    (edges.filter (fun p => left p = v ∨ right p = v)).card = 5 := by decide +kernel

private theorem sum_indeg (o : Pos → Bool) (s : Finset Vertex) :
    ∑ v ∈ s, indeg o v = ∑ p ∈ edges, if head o p ∈ s then 1 else 0 := by
  unfold indeg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact Finset.sum_ite_eq s (head o p) (fun _ => 1)

theorem indeg_total (o : Pos → Bool) : ∑ v, indeg o v = 80 := by
  rw [sum_indeg]
  simp [edge_count]

private theorem internal_count :
    (∑ p ∈ edges, if left p ∈ firstBlock ∧ right p ∈ firstBlock then 1 else 0) = 29 := by
  decide +kernel

private theorem incident_count :
    (∑ p ∈ edges, if left p ∈ firstBlock ∨ right p ∈ firstBlock then 1 else 0) = 31 := by
  decide +kernel

theorem firstBlock_bounds (o : Pos → Bool) :
    29 ≤ ∑ v ∈ firstBlock, indeg o v ∧ ∑ v ∈ firstBlock, indeg o v ≤ 31 := by
  rw [sum_indeg, ← internal_count, ← incident_count]
  constructor
  · apply Finset.sum_le_sum
    intro p _
    cases h : o p <;> by_cases hl : left p ∈ firstBlock <;>
      by_cases hr : right p ∈ firstBlock <;> simp [head, h, hl, hr]
  · apply Finset.sum_le_sum
    intro p _
    cases h : o p <;> by_cases hl : left p ∈ firstBlock <;>
      by_cases hr : right p ∈ firstBlock <;> simp [head, h, hl, hr]

theorem at_most_nineteen (o : Pos → Bool) : (good o).card ≤ 19 := by
  let lower (v : Vertex) : ℕ := if v ∈ good o then 4 else 0
  have hle (v : Vertex) : lower v ≤ indeg o v := by
    dsimp [lower]
    split_ifs with h
    · simpa [good] using h
    · exact Nat.zero_le _
  have hsum : ∑ v, lower v = (good o).card * 4 := by
    simp [lower]
  have htotal := indeg_total o
  have hleSum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hle v)
  by_contra! hcard
  have heq : ∑ v, lower v = ∑ v, indeg o v := by omega
  have heq' := (Finset.sum_eq_sum_iff_of_le (fun v (_ : v ∈ (Finset.univ : Finset Vertex)) => hle v)).mp heq
  have hdvd : 4 ∣ ∑ v ∈ firstBlock, indeg o v := by
    apply Finset.dvd_sum
    intro v _
    rw [← heq' v (Finset.mem_univ v)]
    dsimp [lower]
    split_ifs <;> decide
  obtain ⟨hmin, hmax⟩ := firstBlock_bounds o
  omega

abbrev Edge := {p : Pos // p ∈ edges}

def extendOrientation (o : Edge → Bool) (p : Pos) : Bool :=
  if h : p ∈ edges then o ⟨p, h⟩ else false

@[simp] theorem extendOrientation_edge (o : Edge → Bool) (e : Edge) :
    extendOrientation o e.val = o e := by simp [extendOrientation, e.property]

/-- No orientation of the 80 edges realizes the proposed bound of 20. -/
theorem power_of_two_bound_fails (o : Edge → Bool) :
    (good (extendOrientation o)).card < min (edges.card / 4) (2 * 2^(5-1)) := by
  have h := at_most_nineteen (extendOrientation o)
  rw [edge_count]
  omega

/-- Forget the orientation and retain precisely the edges in the bipartite example. -/
def underlyingGraph : SimpleGraph Vertex :=
  SimpleGraph.fromRel (fun x y => ∃ e ∈ edges, left e = x ∧ right e = y)

theorem underlyingGraph_bipartite :
    underlyingGraph.IsBipartiteWith {v | v.val < 16} {v | 16 ≤ v.val} := by
  constructor
  · exact Set.disjoint_left.mpr (fun _ hx hy => (Nat.not_le_of_lt hx) hy)
  · intro v w h
    rcases h.2 with ⟨e, _, rfl, rfl⟩ | ⟨e, _, rfl, rfl⟩
    · exact Or.inl ⟨e.1.isLt, Nat.le_add_right _ _⟩
    · exact Or.inr ⟨Nat.le_add_right _ _, e.1.isLt⟩

private def treeParent (v : Vertex) : Vertex :=
  ![0, 18, 17, 17, 17, 17, 22, 23, 24, 25, 27, 31, 31, 31, 31, 20,
    2, 0, 0, 0, 0, 0, 15, 15, 15, 15, 6, 11, 11, 11, 11, 5] v

private def parentEdge (v : Vertex) : Pos :=
  let p := treeParent v
  (⟨min p.val v.val % 16, Nat.mod_lt _ (by decide)⟩,
   ⟨max p.val v.val % 16, Nat.mod_lt _ (by decide)⟩)

/-- Each nonroot vertex has an edge to its parent. Six parent steps reach the root. -/
private theorem tree_checks :
    (∀ v, v = 0 ∨ (treeParent v ≠ v ∧ parentEdge v ∈ edges ∧
       ((left (parentEdge v) = treeParent v ∧ right (parentEdge v) = v) ∨
        (left (parentEdge v) = v ∧ right (parentEdge v) = treeParent v)))) ∧
    (∀ v, treeParent^[6] v = 0) := by
  set_option maxHeartbeats 0 in
    set_option maxRecDepth 16384 in
      decide +kernel

theorem underlyingGraph_connected : underlyingGraph.Connected := by
  obtain ⟨hstep, hroot⟩ := tree_checks
  have parent_reachable (v : Vertex) : underlyingGraph.Reachable (treeParent v) v := by
    rcases hstep v with rfl | h
    · exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      apply (SimpleGraph.fromRel_adj _ _ _).2
      refine ⟨h.1, ?_⟩
      rcases h.2.2 with forward | backward
      · exact Or.inl ⟨parentEdge v, h.2.1, forward⟩
      · exact Or.inr ⟨parentEdge v, h.2.1, backward⟩
  have path (n : ℕ) (v : Vertex) : underlyingGraph.Reachable (treeParent^[n] v) v := by
    induction n generalizing v with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (treeParent v)).trans (parent_reachable v)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun v => ?_⟩
  simpa only [hroot] using path 6 v

private def otherEndpoints (v : Vertex) : Finset Vertex :=
  (edges.filter (fun p => left p = v ∨ right p = v)).image
    (fun p => if left p = v then right p else left p)

private theorem otherEndpoints_card : ∀ v : Vertex, (otherEndpoints v).card = 5 := by
  set_option maxRecDepth 100000 in
    set_option maxHeartbeats 0 in
      decide +kernel

private theorem endpoints_ne (p : Pos) : left p ≠ right p := by
  intro h
  have hv := congrArg Fin.val h
  change p.1.val = 16 + p.2.val at hv
  omega

open scoped Classical in
theorem underlyingGraph_regular : underlyingGraph.IsRegularOfDegree 5 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← otherEndpoints_card v]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  constructor
  · intro h
    rcases h.2 with ⟨p, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩
    · exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩, if_pos rfl⟩
    · exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, Or.inr rfl⟩, if_neg (endpoints_ne p)⟩
  · intro h
    rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨he, hv | hv⟩
    · subst v
      rw [if_pos rfl]
      exact ⟨endpoints_ne p, Or.inl ⟨p, he, rfl, rfl⟩⟩
    · subst v
      rw [if_neg (endpoints_ne p)]
      exact ⟨(endpoints_ne p).symm, Or.inr ⟨p, he, rfl, rfl⟩⟩

/-- Direct every edge into its right endpoint except in the three indicated left rows. -/
def attainingOrientation (p : Pos) : Bool :=
  p.1 != 1 && p.1 != 9 && p.1 != 14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem attainingOrientation_card : (good attainingOrientation).card = 19 := by
  decide +kernel

/-- The indegrees depend only on the directions of actual edges. -/
private theorem good_congr {a b : Pos → Bool}
    (h : ∀ p ∈ edges, a p = b p) : good a = good b := by
  have deg_eq (v : Vertex) : indeg a v = indeg b v := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [head, h p hp]
    rfl
  ext v
  simp only [good, Finset.mem_filter, deg_eq]

/-- The greatest possible number of vertices with at least four incoming edges is 19. -/
theorem exact_optimum : IsGreatest
    {m : ℕ | ∃ o : Edge → Bool, (good (extendOrientation o)).card = m} 19 := by
  constructor
  · let best (e : Edge) := attainingOrientation e.val
    refine ⟨best, ?_⟩
    have h : good (extendOrientation best) = good attainingOrientation := by
      apply good_congr
      intro p hp
      simp [extendOrientation, hp, best]
    rw [h, attainingOrientation_card]
  · rintro m ⟨o, rfl⟩
    exact at_most_nineteen _

open scoped Classical in
/-- The connected, simple bipartite example has 32 vertices, degree 5, 80 edges
and exact optimum 19. The bound in the question is 20. -/
theorem counterexample :
    Fintype.card Vertex = 32 ∧
    underlyingGraph.Connected ∧
    underlyingGraph.IsBipartiteWith {v | v.val < 16} {v | 16 ≤ v.val} ∧
    underlyingGraph.IsRegularOfDegree 5 ∧
    edges.card = 80 ∧ min (edges.card / 4) (2 * 2^(5-1)) = 20 ∧
    IsGreatest {m : ℕ | ∃ o : Edge → Bool, (good (extendOrientation o)).card = m} 19 :=
  ⟨Fintype.card_fin _, underlyingGraph_connected, underlyingGraph_bipartite, underlyingGraph_regular,
    edge_count, by rw [edge_count]; decide, exact_optimum⟩

#print axioms at_most_nineteen
#print axioms five_regular
#print axioms underlyingGraph_connected
#print axioms underlyingGraph_bipartite
#print axioms underlyingGraph_regular
#print axioms exact_optimum
#print axioms attainingOrientation_card
#print axioms power_of_two_bound_fails
#print axioms counterexample

end MO498438
