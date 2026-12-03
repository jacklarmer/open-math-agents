import CliqueGraph
import CliqueSound

namespace Mod330.CliqueGraph

private theorem selectedRow_mem {m : Masks} {xs vs : List ℕ} {x r : ℕ}
    (hx : x ∈ vs) (ho : outgoing m xs x = some r) : (x,r) ∈ buildRows m xs vs := by
  induction vs with
  | nil => simp at hx
  | cons v vs ih =>
    rcases List.mem_cons.mp hx with rfl | htail
    · simp [buildRows,ho]
    · cases hv : outgoing m xs v with
      | none => simpa [buildRows,hv] using ih htail
      | some s => simpa only [buildRows,hv] using List.mem_cons_of_mem (v,s) (ih htail)

private theorem lookup_selected {m : Masks} {xs vs : List ℕ} {x r : ℕ}
    (hx : x ∈ vs) (ho : outgoing m xs x = some r) : lookup x (buildRows m xs vs) = r := by
  induction vs with
  | nil => simp at hx
  | cons v vs ih =>
    by_cases he : x = v
    · subst v
      simp [buildRows,ho,lookup]
    · have ht := (List.mem_cons.mp hx).resolve_left he
      cases hv : outgoing m xs v <;> simp [buildRows,hv,lookup,he,ih ht]

private theorem poolOf_bit {rows : Rows} {x r : ℕ} (hx : (x,r) ∈ rows) :
    (poolOf rows).testBit x = true := by
  induction rows with
  | nil => simp at hx
  | cons p tail ih =>
    rcases p with ⟨v,s⟩
    rcases List.mem_cons.mp hx with he | ht
    · cases he
      simp [poolOf,Nat.testBit_or,Nat.shiftLeft_eq]
    · simp [poolOf,Nat.testBit_or,ih ht]

private theorem reverseMask_bit {rows : Rows} {x y r : ℕ} (hr : (x,r) ∈ rows)
    (he : r.testBit y = true) : (reverseMask y rows).testBit x = true := by
  induction rows with
  | nil => simp at hr
  | cons p tail ih =>
    rcases p with ⟨v,s⟩
    rcases List.mem_cons.mp hr with hrow | ht
    · cases hrow
      simp [reverseMask,he,Nat.testBit_or,Nat.shiftLeft_eq]
    · cases hvs : s.testBit y <;> simp [reverseMask,hvs,Nat.testBit_or,ih ht]

/-- Individually sound outgoing rows at four covered vertices survive the
board's mutual-edge test and reach the full nine-point leaf. -/
theorem board_of_four {xs : List ℕ} {pool : ℕ} {m : Masks} {a b c d : ℕ}
    (hcore : coreBounds xs = some m) (hpool : pool < 2^330)
    (hcoords : ∀ x ∈ [a,b,c,d], (allowedPool m pool).testBit x = true)
    (hout : ∀ x ∈ [a,b,c,d], ∃ r, outgoing m xs x = some r ∧
      ∀ y ∈ [a,b,c,d], y ≠ x → r.testBit y = true)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hlegal : legalNine (xs++[a,b,c,d]) = true) : board xs pool = true := by
  let p := allowedPool m pool
  let vs := Clique.members 330 p
  let rows := buildRows m xs vs
  have hp : p < 2^330 := Nat.lt_of_le_of_lt Nat.and_le_left hpool
  have hvs (x : ℕ) (hx : x ∈ [a,b,c,d]) : x ∈ vs := Clique.mem_members hp (hcoords x hx)
  have vertices (x : ℕ) (hx : x ∈ [a,b,c,d]) : (p &&& poolOf rows).testBit x = true := by
    obtain ⟨r,hr,_⟩ := hout x hx
    exact (by simpa only [Nat.testBit_and,Bool.and_eq_true] using
      And.intro (hcoords x hx) (poolOf_bit (selectedRow_mem (hvs x hx) hr)))
  have edges (x y : ℕ) (hx : x ∈ [a,b,c,d]) (hy : y ∈ [a,b,c,d]) (hxy : x < y) :
      (mutualAdj rows x).testBit y = true := by
    obtain ⟨r,hr,he⟩ := hout x hx
    obtain ⟨s,hs,hf⟩ := hout y hy
    have hlook : lookup x rows = r := lookup_selected (hvs x hx) hr
    have hrev := reverseMask_bit (selectedRow_mem (hvs y hy) hs) (hf x hx hxy.ne)
    simp only [mutualAdj,Nat.testBit_and,hlook,Bool.and_eq_true]
    exact ⟨he y hy hxy.ne',hrev⟩
  have ha : a ∈ [a,b,c,d] := by simp
  have hb : b ∈ [a,b,c,d] := by simp
  have hc : c ∈ [a,b,c,d] := by simp
  have hd : d ∈ [a,b,c,d] := by simp
  simp only [board,hcore]
  exact Clique.four_of_witness (Nat.lt_of_le_of_lt Nat.and_le_left hp) hab hbc hcd
    (vertices a ha) (vertices b hb) (vertices c hc) (vertices d hd)
    (edges a b ha hb hab) (edges a c ha hc (hab.trans hbc))
    (edges a d ha hd (hab.trans (hbc.trans hcd))) (edges b c hb hc hbc)
    (edges b d hb hd (hbc.trans hcd)) (edges c d hc hd hcd) hlegal

#print axioms board_of_four
end Mod330.CliqueGraph
