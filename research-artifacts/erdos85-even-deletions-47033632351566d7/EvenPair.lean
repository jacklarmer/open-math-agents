import OMAReductions.R_Erdos85_erdos_85_R1
import Mathlib

/-! Relabeling and uniqueness are from @desenyon (Erdős 85, R1).
The adjacency-matrix trace argument is due to @Salofe (PR #6825, Erdős 552). -/

namespace Erdos85Pair
open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos85_erdos_85_R1

/-- No d-regular graph with d ≥ 3 on d(d-1)+1 vertices has exactly one common
neighbour for every pair of distinct vertices. -/
theorem no_friendship {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = d)
    (hone : ∀ u w, u ≠ w → ((G.neighborFinset u).filter (fun x => G.Adj x w)).card = 1)
    (hN : N = d * (d - 1) + 1) (hd : 3 ≤ d) : False := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d - 1 ≠ 1 by omega)
  have := Fact.mk hp
  have hd1 : ((d - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
  have hdeq : (d : ZMod p) = 1 := by
    have : d = (d - 1) + 1 := by omega
    rw [this, Nat.cast_add, hd1, Nat.cast_one, zero_add]
  have hAA : G.adjMatrix (ZMod p) * G.adjMatrix (ZMod p) = Matrix.of fun _ _ => 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [adjMatrix_mul_self_apply_self, hreg]
      simp [hdeq]
    · rw [adjMatrix_mul_apply]
      simp only [adjMatrix_apply]
      rw [Finset.sum_boole, hone i j hij]
      simp
  have hAJ : G.adjMatrix (ZMod p) * (Matrix.of fun _ _ => (1 : ZMod p)) =
      Matrix.of fun _ _ => 1 := by
    ext i j
    rw [adjMatrix_mul_apply]
    simp only [Matrix.of_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [card_neighborFinset_eq_degree, hreg, hdeq]
  have hpow : ∀ k : ℕ, G.adjMatrix (ZMod p) ^ (k + 2) = Matrix.of fun _ _ => 1 := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_two, hAA]
    | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ', ih, hAJ]
  have htr : Matrix.trace (G.adjMatrix (ZMod p) ^ p) = 0 := by
    rw [ZMod.trace_pow_card, trace_adjMatrix, zero_pow hp.ne_zero]
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hAp := hpow k
  rw [← hk] at hAp
  rw [hAp] at htr
  have htrJ : Matrix.trace (Matrix.of fun _ _ => (1 : ZMod p) : Matrix (Fin N) (Fin N) (ZMod p))
      = (N : ZMod p) := by
    simp [Matrix.trace]
  rw [htrJ, hN] at htr
  push_cast at htr
  rw [hd1, mul_zero, zero_add] at htr
  exact one_ne_zero htr

/-- Two vertices with no common neighbor can be deleted at a cost of at most
one incident edge per remaining vertex. -/
theorem delete_pair {M n d : ℕ} (G : SimpleGraph (Fin M)) (hfree : ¬ cycleGraph 4 ⊑ G)
    (hdeg : d+1 ≤ G.minDegree) (hn : 0 < n) (hM : M = n+2)
    {u v : Fin M} (hne : u ≠ v) (hsep : ¬ ∃ w, G.Adj u w ∧ G.Adj w v) :
    d < Erdos85.f n := by
  classical
  let D : Finset (Fin M) := {u,v}
  let R := univ \ D
  have hD : D.card = 2 := Finset.card_pair hne
  have hR : R.card = n := by simp [R, Finset.card_sdiff_of_subset, hD, hM]
  apply realize_induced G hfree R hn hR
  intro x _
  let A := G.neighborFinset x
  have split : A.card = (A ∩ R).card + (A ∩ D).card := by
    have heq : A ∩ R = A \ D := by ext; simp [R]
    rw [heq, Finset.card_sdiff_add_card_inter]
  have small : (A ∩ D).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, hd⟩ := Finset.mem_inter.mp ha
    obtain ⟨hb, he⟩ := Finset.mem_inter.mp hb
    have ha' := (G.mem_neighborFinset x a).mp ha
    have hb' := (G.mem_neighborFinset x b).mp hb
    simp only [D, mem_insert, mem_singleton] at hd he
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl
    · rfl
    · exact False.elim (hsep ⟨x,ha'.symm,hb'⟩)
    · exact False.elim (hsep ⟨x,hb'.symm,ha'⟩)
    · rfl
  have low : d+1 ≤ A.card := hdeg.trans (G.minDegree_le_degree x)
  change d ≤ (A ∩ R).card
  omega

/-- The strongly regular graph parameter identity counts the edges from a fixed
vertex's neighbors to its nonneighbors. With a unique common neighbor for every
pair of distinct vertices it determines the order. -/
theorem regular_unique_order {M r : ℕ} (G : SimpleGraph (Fin M)) [DecidableRel G.Adj]
    (hM : 0 < M) (hr : 2 ≤ r) (hreg : ∀ v, G.degree v = r)
    (hone : ∀ u w, u ≠ w → ((G.neighborFinset u).filter (fun x => G.Adj x w)).card = 1) :
    M = r*(r-1)+1 := by
  have hcommon (u w : Fin M) (hne : u ≠ w) : Fintype.card (G.commonNeighbors u w) = 1 := by
    rw [← Set.toFinset_card]
    convert hone u w hne using 2
    ext x
    simp only [Set.mem_toFinset, mem_commonNeighbors, mem_filter, mem_neighborFinset]
    exact and_congr_right fun _ => G.adj_comm w x
  have srg : G.IsSRGWith M r 1 1 :=
    ⟨Fintype.card_fin M, hreg, fun u w edge => hcommon u w edge.ne,
      fun u w distinct _ => hcommon u w distinct⟩
  have count := srg.param_eq G hM
  simp only [mul_one] at count
  have bound := G.degree_lt_card_verts ⟨0,hM⟩
  rw [hreg,Fintype.card_fin] at bound
  have exp : r-1 = r-1-1+1 := by omega
  calc
    M = r*(r-1-1)+r+1 := by omega
    _ = r*(r-1)+1 := by conv_rhs => rw [exp, Nat.mul_add, Nat.mul_one]

/-- A regular C4-free graph on more than three vertices of degree at least two
always contains two vertices without a common neighbor. -/
theorem separated_pair {M r : ℕ} (G : SimpleGraph (Fin M))
    (hM : 3 < M) (hr : 2 ≤ r) (hfree : ¬ cycleGraph 4 ⊑ G) (hreg : G.IsRegularOfDegree r) :
    ∃ u v, u ≠ v ∧ ¬ ∃ x, G.Adj u x ∧ G.Adj x v := by
  classical
  by_contra nope
  have one (u v : Fin M) (hne : u ≠ v) :
      ((G.neighborFinset u).filter (fun x => G.Adj x v)).card = 1 := by
    have ex : ∃ x, G.Adj u x ∧ G.Adj x v := by
      by_contra h
      exact nope ⟨u,v,hne,h⟩
    obtain ⟨x,hux,hxv⟩ := ex
    apply Finset.card_eq_one.mpr
    refine ⟨x, ?_⟩
    ext y
    simp only [mem_filter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨huy,hyv⟩
      exact unique_common G hfree hne huy hyv.symm hux hxv.symm
    · rintro rfl
      exact ⟨hux,hxv⟩
  have order := regular_unique_order G (by omega) hr hreg one
  by_cases h : r = 2
  · subst r
    omega
  · exact no_friendship G hreg one order (by omega)

/-- The two-deletion case of the exceptional interval for every odd target
degree and every retained order at least two. -/
theorem interpolate_two {M n d : ℕ} (hn : 2 ≤ n) (hM : M = n+2) (hd : Odd d)
    (hhigh : d+1 < Erdos85.f M)
    (hobs : ∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d+1 ≤ G.minDegree →
        G.IsRegularOfDegree (d+1) ∧ ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) :
    d < Erdos85.f n := by
  obtain ⟨G,hfree,hdeg⟩ := lt_threshold_iff.mp hhigh
  have hreg := (hobs G hfree hdeg).1
  obtain ⟨t,ht⟩ := hd
  obtain ⟨u,v,huv,hsep⟩ := separated_pair G (by omega) (by omega) hfree hreg
  exact delete_pair G hfree hdeg (by omega) hM huv hsep

/-- Two extra vertices raise the four-cycle degree threshold by at most one. -/
theorem threshold_two {n : ℕ} (hn : 2 ≤ n) : Erdos85.f (n+2) ≤ Erdos85.f n + 1 := by
  classical
  have pos : 0 < Erdos85.f n := by
    apply lt_threshold_iff.mpr
    refine ⟨⊥, ?_, Nat.zero_le _⟩
    rintro ⟨c⟩
    exact c.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  by_contra! high
  obtain ⟨G,hfree,hdeg⟩ := lt_threshold_iff.mp high
  have hreg := (obstruction (M := n+2) (n := n) (d := Erdos85.f n) (by omega)
    (by omega) (by omega) le_rfl G hfree hdeg).2.1
  obtain ⟨u,v,huv,hsep⟩ := separated_pair G (by omega) (by omega) hfree hreg
  exact (Nat.lt_irrefl _) (delete_pair G hfree hdeg (by omega) rfl huv hsep)

end Erdos85Pair

#print axioms Erdos85Pair.interpolate_two
#print axioms Erdos85Pair.threshold_two
