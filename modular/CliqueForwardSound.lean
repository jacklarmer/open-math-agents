import CliqueForward
import CliqueBad

namespace Mod330.Clique

private theorem bit_of_mem_members {fuel mask x : ℕ} (h : x ∈ members fuel mask) :
    mask.testBit x = true := by
  induction fuel generalizing mask with
  | zero => simp [members] at h
  | succ n ih =>
    by_cases he : mask = 0
    · simp [members,he] at h
    · rw [members,if_neg he,List.mem_cons] at h
      rcases h with rfl | hh
      · exact Nat.testBit_log2 he
      · have hb := ih hh
        rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at hb
        exact hb.2

private theorem neighborsAfter_iff {pool row x y : ℕ} :
    (neighborsAfter pool row x).testBit y = true ↔
      pool.testBit y = true ∧ row.testBit y = true ∧ x < y := by
  by_cases h : y < x+1
  · have he : ¬ x < y := by omega
    simp [neighborsAfter,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_mod_two_pow,h,he]
  · have he : x < y := by omega
    simp [neighborsAfter,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_mod_two_pow,h,he]

/-- Adding vertices or forward edges preserves every successful leaf. -/
theorem four_mono {p q : ℕ} {adj adj' : ℕ → ℕ} {leaf : ℕ → ℕ → ℕ → ℕ → Bool}
    (hq : q < 2^330) (hpool : ∀ x, p.testBit x = true → q.testBit x = true)
    (hadj : ∀ x y, (adj x).testBit y = true → (adj' x).testBit y = true)
    (h : four p adj leaf = true) : four q adj' leaf = true := by
  obtain ⟨a,ha,ha'⟩ := List.any_eq_true.mp h
  obtain ⟨b,hb,hb'⟩ := List.any_eq_true.mp ha'
  obtain ⟨c,hc,hc'⟩ := List.any_eq_true.mp hb'
  obtain ⟨d,hd,hl⟩ := List.any_eq_true.mp hc'
  have ab := neighborsAfter_iff.mp (bit_of_mem_members hb)
  have bc := neighborsAfter_iff.mp (bit_of_mem_members hc)
  have ac := neighborsAfter_iff.mp bc.1
  have cd := neighborsAfter_iff.mp (bit_of_mem_members hd)
  have bd := neighborsAfter_iff.mp cd.1
  have ad := neighborsAfter_iff.mp bd.1
  exact four_of_witness hq ab.2.2 bc.2.2 cd.2.2 (hpool _ (bit_of_mem_members ha))
    (hpool _ ab.1) (hpool _ ac.1) (hpool _ ad.1) (hadj _ _ ab.2.1)
    (hadj _ _ ac.2.1) (hadj _ _ ad.2.1) (hadj _ _ bc.2.1) (hadj _ _ bd.2.1)
    (hadj _ _ cd.2.1) hl

end Mod330.Clique

namespace Mod330.CliqueGraph

private theorem and_bit_left {p q i : ℕ} (h : (p &&& q).testBit i = true) :
    p.testBit i = true := by
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  exact h.1

private theorem lookup_outgoing {m : Masks} {xs : List ℕ} (vs : List ℕ) (x y : ℕ)
    (hb : (lookup x (buildRows m xs vs)).testBit y = true) :
    ((outgoing m xs x).getD 0).testBit y = true := by
  induction vs with
  | nil => simp [lookup,buildRows] at hb
  | cons v vs ih =>
    cases ho : outgoing m xs v with
    | none => exact ih (by simpa only [buildRows,ho] using hb)
    | some r =>
      by_cases he : x = v
      · subst v
        simpa [buildRows,lookup,ho] using hb
      · exact ih (by simpa [buildRows,lookup,ho,he] using hb)

private theorem oldAdj_of_outgoing {m : Masks} {xs : List ℕ} {x y : ℕ}
    (h : ((outgoing m xs x).getD 0).testBit y = true) : (oldAdj m x).testBit y = true := by
  cases hr : signedRow x xs with
  | none => simp [outgoing,hr] at h
  | some r =>
    have ho : outgoing m xs x = some (oldAdj m x &&& (full ^^^ rot r x)) := by
      simp [outgoing,hr]
    rw [ho] at h
    exact and_bit_left h

theorem forwardFresh_of_board {xs : List ℕ} {pool : ℕ} (hp : pool < 2^330)
    (h : board xs pool = true) : forwardFresh xs pool = true := by
  cases hc : coreBounds xs with
  | none => simp [board,hc] at h
  | some m =>
    simp only [board,hc] at h
    simp only [forwardFresh,hc]
    apply Clique.four_mono (Nat.lt_of_le_of_lt Nat.and_le_left hp) _ _ h
    · intro x hx
      exact and_bit_left hx
    · intro x y hy
      apply lookup_outgoing (Clique.members 330 (allowedPool m pool)) x y
      exact and_bit_left hy

theorem forward_of_forwardFresh {xs : List ℕ} {pool : ℕ} (hp : pool < 2^330)
    (h : forwardFresh xs pool = true) : forward xs pool = true := by
  cases hc : coreBounds xs with
  | none => simp [forwardFresh,hc] at h
  | some m =>
    simp only [forwardFresh,hc] at h
    simp only [forward,hc]
    exact Clique.four_mono (Nat.lt_of_le_of_lt Nat.and_le_left hp) (fun _ h => h)
      (fun _ _ he => oldAdj_of_outgoing he) h

theorem forward_of_board {xs : List ℕ} {pool : ℕ} (hp : pool < 2^330)
    (h : board xs pool = true) : forward xs pool = true :=
  forward_of_forwardFresh hp (forwardFresh_of_board hp h)

open CliqueSound

theorem forward_of_bad_of_four {xs : List ℕ} {pool : ℕ} {A : Finset V} (ha : Bad A)
    (hxs : ∀ n ∈ xs, n < 330) (hn : (xs.map (fun n : ℕ => (n:V))).Nodup)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) (hbound : pool < 2^330)
    (hm : ∀ y ∈ A \ points xs, pool.testBit y.val = true) : forward xs pool = true :=
  forward_of_board hbound (board_of_bad_of_four ha hxs hn hsub hw hbound hm)

theorem forwardFresh_of_bad_of_four {xs : List ℕ} {pool : ℕ} {A : Finset V} (ha : Bad A)
    (hxs : ∀ n ∈ xs, n < 330) (hn : (xs.map (fun n : ℕ => (n:V))).Nodup)
    (hsub : points xs ⊆ A) (hw : (points xs).card = 5) (hbound : pool < 2^330)
    (hm : ∀ y ∈ A \ points xs, pool.testBit y.val = true) : forwardFresh xs pool = true :=
  forwardFresh_of_board hbound (board_of_bad_of_four ha hxs hn hsub hw hbound hm)

#print axioms forward_of_board
#print axioms forward_of_bad_of_four
#print axioms forwardFresh_of_bad_of_four
end Mod330.CliqueGraph
