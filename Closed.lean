import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1
import Mathlib

-- Source module SixCheck
section
namespace Mod110.Check

abbrev Row := Nat × Nat

def full : Nat := 2^110 - 1
def rot (m d : Nat) : Nat := ((m <<< d) &&& full) ||| (m >>> (110-d))
def gap (a b : Nat) : Nat := (a+110-b)%110
def extend (m a b : Nat) : Nat := m ||| rot m (gap b a) ||| rot m (gap a b)

/-- Construct the signed-difference row at the proposed new center, checking
for an internal centered collision as each old point is inserted. -/
def fresh (b : Nat) : Nat → List Row → Option Nat
  | m, [] => some m
  | m, (a,_)::rs =>
    if m.testBit (gap a b) then none else fresh b (extend m b a) rs

def next (rs : List Row) (b : Nat) : Option (List Row) := do
  let m ← fresh b 1 rs
  return (b,m) :: rs.map (fun (a,s) => (a,extend s a b))

def unionRows (rs : List Row) := rs.foldl (fun m r => m ||| r.2) 0
def forbidden (rs : List Row) := rs.foldl (fun m r => m ||| rot r.2 r.1) 0

def after (p b : Nat) (rs : List Row) : Nat :=
  p &&& (full ^^^ ((2^(b+1)-1) ||| forbidden rs))

def members : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p =>
    if p = 0 then [] else
    let i := p.log2
    i :: members n (p % 2^i)

def covered : Nat → List Row → Nat → Bool
  | 0, rs, _ => unionRows rs == full
  | n+1, rs, pool =>
    unionRows rs == full || (members 110 pool).all (fun b =>
      match next rs b with
      | none => true
      | some t => covered n t (after pool b t))

def base : List Row := [(0,1 ||| 2 ||| (1 <<< 109)),(1,1 ||| 2 ||| (1 <<< 109))]
def initialPool := full ^^^ forbidden base
def verify := covered 4 base initialPool

end Mod110.Check
end

-- Source module SixParts
section
namespace Mod110.Check

def checkedPair (x y : Nat) : Bool :=
  match next base x with
  | none => true
  | some rx =>
    let p := after initialPool x rx
    match next rx y with
    | none => true
    | some ry => covered 2 ry (after p y ry)

def checkedFirst (x : Nat) : Bool :=
  match next base x with
  | none => true
  | some rx => covered 3 rx (after initialPool x rx)

def secondDomain (x : Nat) : List Nat :=
  match next base x with
  | none => []
  | some r => members 110 (after initialPool x r)

def Every (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | x::xs => P x ∧ Every P xs

theorem fromEvery {P : Nat → Prop} {xs : List Nat} (h : Every P xs) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

theorem verify_of_first (h : ∀ x ∈ members 110 initialPool, checkedFirst x = true) :
    verify = true := by
  rw [verify, covered, Bool.or_eq_true_iff]
  refine Or.inr (List.all_eq_true.mpr ?_)
  intro x hx
  cases hn : next base x <;> simpa only [checkedFirst,hn] using h x hx

theorem first_of_pairs {x : Nat} (h : ∀ rx, next base x = some rx →
    ∀ y ∈ members 110 (after initialPool x rx), checkedPair x y = true) :
    checkedFirst x = true := by
  cases eqx : next base x with
  | none => simp [checkedFirst,eqx]
  | some rx =>
    simp only [checkedFirst,eqx]
    change covered (2+1) rx (after initialPool x rx) = true
    rw [covered, Bool.or_eq_true_iff]
    right
    apply List.all_eq_true.mpr
    intro y hy
    cases hn : next rx y <;> simpa only [checkedPair,eqx,hn] using h rx eqx y hy

theorem first_of_domain {x : Nat} {ys : List Nat} (he : secondDomain x = ys)
    (h : Every (fun y => checkedPair x y = true) ys) : checkedFirst x = true := by
  apply first_of_pairs
  intro rx hr y hy
  exact fromEvery h y (he ▸ (by simpa only [secondDomain,hr] using hy))

end Mod110.Check
end

-- Source module SixClosed
section
namespace Mod110.Check.SixClosed
private def ys108 : List Nat := []
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok108 : checkedFirst 108 = true := by
  apply first_of_domain (ys := ys108) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys107 : List Nat := []
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok107 : checkedFirst 107 = true := by
  apply first_of_domain (ys := ys107) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys106 : List Nat := [108]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok106 : checkedFirst 106 = true := by
  apply first_of_domain (ys := ys106) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys105 : List Nat := [108, 107]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok105 : checkedFirst 105 = true := by
  apply first_of_domain (ys := ys105) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys104 : List Nat := [108, 107, 106]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok104 : checkedFirst 104 = true := by
  apply first_of_domain (ys := ys104) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys103 : List Nat := [108, 107, 106, 105]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok103 : checkedFirst 103 = true := by
  apply first_of_domain (ys := ys103) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys102 : List Nat := [108, 107, 106, 105, 104]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok102 : checkedFirst 102 = true := by
  apply first_of_domain (ys := ys102) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys101 : List Nat := [108, 107, 106, 105, 104, 103]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok101 : checkedFirst 101 = true := by
  apply first_of_domain (ys := ys101) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys100 : List Nat := [108, 107, 106, 105, 104, 103, 102]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok100 : checkedFirst 100 = true := by
  apply first_of_domain (ys := ys100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys99 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok99 : checkedFirst 99 = true := by
  apply first_of_domain (ys := ys99) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys98 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok98 : checkedFirst 98 = true := by
  apply first_of_domain (ys := ys98) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys97 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok97 : checkedFirst 97 = true := by
  apply first_of_domain (ys := ys97) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys96 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok96 : checkedFirst 96 = true := by
  apply first_of_domain (ys := ys96) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys95 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok95 : checkedFirst 95 = true := by
  apply first_of_domain (ys := ys95) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys94 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok94 : checkedFirst 94 = true := by
  apply first_of_domain (ys := ys94) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys93 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok93 : checkedFirst 93 = true := by
  apply first_of_domain (ys := ys93) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys92 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok92 : checkedFirst 92 = true := by
  apply first_of_domain (ys := ys92) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys91 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok91 : checkedFirst 91 = true := by
  apply first_of_domain (ys := ys91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys90 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok90 : checkedFirst 90 = true := by
  apply first_of_domain (ys := ys90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys89 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok89 : checkedFirst 89 = true := by
  apply first_of_domain (ys := ys89) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys88 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok88 : checkedFirst 88 = true := by
  apply first_of_domain (ys := ys88) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys87 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok87 : checkedFirst 87 = true := by
  apply first_of_domain (ys := ys87) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys86 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok86 : checkedFirst 86 = true := by
  apply first_of_domain (ys := ys86) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys85 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok85 : checkedFirst 85 = true := by
  apply first_of_domain (ys := ys85) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys84 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok84 : checkedFirst 84 = true := by
  apply first_of_domain (ys := ys84) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys83 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok83 : checkedFirst 83 = true := by
  apply first_of_domain (ys := ys83) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys82 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok82 : checkedFirst 82 = true := by
  apply first_of_domain (ys := ys82) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys81 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok81 : checkedFirst 81 = true := by
  apply first_of_domain (ys := ys81) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys80 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok80 : checkedFirst 80 = true := by
  apply first_of_domain (ys := ys80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys79 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok79 : checkedFirst 79 = true := by
  apply first_of_domain (ys := ys79) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys78 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok78 : checkedFirst 78 = true := by
  apply first_of_domain (ys := ys78) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys77 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok77 : checkedFirst 77 = true := by
  apply first_of_domain (ys := ys77) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys76 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok76 : checkedFirst 76 = true := by
  apply first_of_domain (ys := ys76) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys75 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok75 : checkedFirst 75 = true := by
  apply first_of_domain (ys := ys75) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys74 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok74 : checkedFirst 74 = true := by
  apply first_of_domain (ys := ys74) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys73 : List Nat := [107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok73 : checkedFirst 73 = true := by
  apply first_of_domain (ys := ys73) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys72 : List Nat := [108, 107, 106, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok72 : checkedFirst 72 = true := by
  apply first_of_domain (ys := ys72) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys71 : List Nat := [108, 107, 106, 105, 104, 103, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok71 : checkedFirst 71 = true := by
  apply first_of_domain (ys := ys71) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys70 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok70 : checkedFirst 70 = true := by
  apply first_of_domain (ys := ys70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys69 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok69 : checkedFirst 69 = true := by
  apply first_of_domain (ys := ys69) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys68 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok68 : checkedFirst 68 = true := by
  apply first_of_domain (ys := ys68) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys67 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok67 : checkedFirst 67 = true := by
  apply first_of_domain (ys := ys67) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys66 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok66 : checkedFirst 66 = true := by
  apply first_of_domain (ys := ys66) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys65 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok65 : checkedFirst 65 = true := by
  apply first_of_domain (ys := ys65) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys64 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok64 : checkedFirst 64 = true := by
  apply first_of_domain (ys := ys64) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys63 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok63 : checkedFirst 63 = true := by
  apply first_of_domain (ys := ys63) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys62 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok62 : checkedFirst 62 = true := by
  apply first_of_domain (ys := ys62) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys61 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 71, 70, 69, 68, 67, 66, 65, 64, 63]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok61 : checkedFirst 61 = true := by
  apply first_of_domain (ys := ys61) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys60 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 68, 67, 66, 65, 64, 63, 62]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok60 : checkedFirst 60 = true := by
  apply first_of_domain (ys := ys60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys59 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 65, 64, 63, 62, 61]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok59 : checkedFirst 59 = true := by
  apply first_of_domain (ys := ys59) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys58 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 62, 61, 60]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok58 : checkedFirst 58 = true := by
  apply first_of_domain (ys := ys58) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys57 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 59]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok57 : checkedFirst 57 = true := by
  apply first_of_domain (ys := ys57) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys56 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok56 : checkedFirst 56 = true := by
  apply first_of_domain (ys := ys56) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys55 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok55 : checkedFirst 55 = true := by
  apply first_of_domain (ys := ys55) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys54 : List Nat := [106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok54 : checkedFirst 54 = true := by
  apply first_of_domain (ys := ys54) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys53 : List Nat := [108, 107, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 55]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok53 : checkedFirst 53 = true := by
  apply first_of_domain (ys := ys53) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys52 : List Nat := [108, 107, 106, 105, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 56, 55, 54]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok52 : checkedFirst 52 = true := by
  apply first_of_domain (ys := ys52) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys51 : List Nat := [108, 107, 106, 105, 104, 103, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 57, 56, 55, 54, 53]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok51 : checkedFirst 51 = true := by
  apply first_of_domain (ys := ys51) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys50 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 58, 57, 56, 55, 54, 53, 52]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok50 : checkedFirst 50 = true := by
  apply first_of_domain (ys := ys50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys49 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 59, 58, 57, 56, 55, 54, 53, 52, 51]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok49 : checkedFirst 49 = true := by
  apply first_of_domain (ys := ys49) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys48 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok48 : checkedFirst 48 = true := by
  apply first_of_domain (ys := ys48) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys47 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok47 : checkedFirst 47 = true := by
  apply first_of_domain (ys := ys47) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys46 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok46 : checkedFirst 46 = true := by
  apply first_of_domain (ys := ys46) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys45 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok45 : checkedFirst 45 = true := by
  apply first_of_domain (ys := ys45) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys44 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok44 : checkedFirst 44 = true := by
  apply first_of_domain (ys := ys44) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys43 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok43 : checkedFirst 43 = true := by
  apply first_of_domain (ys := ys43) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys42 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok42 : checkedFirst 42 = true := by
  apply first_of_domain (ys := ys42) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys41 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 80, 79, 78, 77, 76, 75, 74, 73, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok41 : checkedFirst 41 = true := by
  apply first_of_domain (ys := ys41) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys40 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 78, 77, 76, 75, 74, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok40 : checkedFirst 40 = true := by
  apply first_of_domain (ys := ys40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys39 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 76, 75, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok39 : checkedFirst 39 = true := by
  apply first_of_domain (ys := ys39) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys38 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok38 : checkedFirst 38 = true := by
  apply first_of_domain (ys := ys38) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys37 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok37 : checkedFirst 37 = true := by
  apply first_of_domain (ys := ys37) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys36 : List Nat := [108, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok36 : checkedFirst 36 = true := by
  apply first_of_domain (ys := ys36) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys35 : List Nat := [108, 107, 106, 105, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 73, 72, 71, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok35 : checkedFirst 35 = true := by
  apply first_of_domain (ys := ys35) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys34 : List Nat := [108, 107, 106, 105, 104, 103, 102, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 74, 73, 72, 71, 70, 69, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok34 : checkedFirst 34 = true := by
  apply first_of_domain (ys := ys34) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys33 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 75, 74, 73, 72, 71, 70, 69, 68, 67, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok33 : checkedFirst 33 = true := by
  apply first_of_domain (ys := ys33) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys32 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok32 : checkedFirst 32 = true := by
  apply first_of_domain (ys := ys32) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys31 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 91, 90, 89, 88, 87, 86, 85, 84, 83, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok31 : checkedFirst 31 = true := by
  apply first_of_domain (ys := ys31) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys30 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 88, 87, 86, 85, 84, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok30 : checkedFirst 30 = true := by
  apply first_of_domain (ys := ys30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys29 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 85, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok29 : checkedFirst 29 = true := by
  apply first_of_domain (ys := ys29) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys28 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok28 : checkedFirst 28 = true := by
  apply first_of_domain (ys := ys28) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys27 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 81, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok27 : checkedFirst 27 = true := by
  apply first_of_domain (ys := ys27) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys26 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 82, 81, 80, 79, 78, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok26 : checkedFirst 26 = true := by
  apply first_of_domain (ys := ys26) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys25 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 83, 82, 81, 80, 79, 78, 77, 76, 75, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok25 : checkedFirst 25 = true := by
  apply first_of_domain (ys := ys25) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys24 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok24 : checkedFirst 24 = true := by
  apply first_of_domain (ys := ys24) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys23 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok23 : checkedFirst 23 = true := by
  apply first_of_domain (ys := ys23) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys22 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok22 : checkedFirst 22 = true := by
  apply first_of_domain (ys := ys22) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys21 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok21 : checkedFirst 21 = true := by
  apply first_of_domain (ys := ys21) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys20 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok20 : checkedFirst 20 = true := by
  apply first_of_domain (ys := ys20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys19 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok19 : checkedFirst 19 = true := by
  apply first_of_domain (ys := ys19) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys18 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok18 : checkedFirst 18 = true := by
  apply first_of_domain (ys := ys18) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys17 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok17 : checkedFirst 17 = true := by
  apply first_of_domain (ys := ys17) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys16 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok16 : checkedFirst 16 = true := by
  apply first_of_domain (ys := ys16) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok15 : checkedFirst 15 = true := by
  apply first_of_domain (ys := ys15) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys14 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok14 : checkedFirst 14 = true := by
  apply first_of_domain (ys := ys14) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys13 : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok13 : checkedFirst 13 = true := by
  apply first_of_domain (ys := ys13) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys12 : List Nat := [108, 107, 106, 105, 104, 103, 102, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok12 : checkedFirst 12 = true := by
  apply first_of_domain (ys := ys12) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys11 : List Nat := [108, 107, 106, 105, 104, 103, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 20, 19, 18, 17, 16, 15, 14, 13]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok11 : checkedFirst 11 = true := by
  apply first_of_domain (ys := ys11) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys10 : List Nat := [108, 107, 106, 105, 104, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 28, 27, 26, 25, 24, 23, 22, 21, 18, 17, 16, 15, 14, 13, 12]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok10 : checkedFirst 10 = true := by
  apply first_of_domain (ys := ys10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys9 : List Nat := [108, 107, 106, 105, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 25, 24, 23, 22, 21, 20, 19, 16, 15, 14, 13, 12, 11]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok9 : checkedFirst 9 = true := by
  apply first_of_domain (ys := ys9) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys8 : List Nat := [108, 107, 106, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 22, 21, 20, 19, 18, 17, 14, 13, 12, 11, 10]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok8 : checkedFirst 8 = true := by
  apply first_of_domain (ys := ys8) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys7 : List Nat := [108, 107, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16, 15, 12, 11, 10, 9]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok7 : checkedFirst 7 = true := by
  apply first_of_domain (ys := ys7) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys6 : List Nat := [108, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 16, 15, 14, 13, 10, 9, 8]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok6 : checkedFirst 6 = true := by
  apply first_of_domain (ys := ys6) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5 : List Nat := [103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 13, 12, 11, 8, 7]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok5 : checkedFirst 5 = true := by
  apply first_of_domain (ys := ys5) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys4 : List Nat := [104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 10, 9, 6]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok4 : checkedFirst 4 = true := by
  apply first_of_domain (ys := ys4) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys3 : List Nat := [105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 7]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem ok3 : checkedFirst 3 = true := by
  apply first_of_domain (ys := ys3) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def xs : List Nat := [108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem rootDomain : members 110 initialPool = xs := by decide +kernel
set_option maxRecDepth 50000 in
theorem closed : verify = true := by
  apply verify_of_first
  rw [rootDomain]
  apply fromEvery
  exact ⟨ok108,ok107,ok106,ok105,ok104,ok103,ok102,ok101,ok100,ok99,ok98,ok97,ok96,ok95,ok94,ok93,ok92,ok91,ok90,ok89,ok88,ok87,ok86,ok85,ok84,ok83,ok82,ok81,ok80,ok79,ok78,ok77,ok76,ok75,ok74,ok73,ok72,ok71,ok70,ok69,ok68,ok67,ok66,ok65,ok64,ok63,ok62,ok61,ok60,ok59,ok58,ok57,ok56,ok55,ok54,ok53,ok52,ok51,ok50,ok49,ok48,ok47,ok46,ok45,ok44,ok43,ok42,ok41,ok40,ok39,ok38,ok37,ok36,ok35,ok34,ok33,ok32,ok31,ok30,ok29,ok28,ok27,ok26,ok25,ok24,ok23,ok22,ok21,ok20,ok19,ok18,ok17,ok16,ok15,ok14,ok13,ok12,ok11,ok10,ok9,ok8,ok7,ok6,ok5,ok4,ok3, True.intro⟩
end Mod110.Check.SixClosed
end

-- Source module SixBasic
section
namespace Mod110

abbrev V := ZMod 110

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

end Mod110
end

-- Source module SixBitSupport
section
namespace Mod110.Bits

open Finset


/-- One bit for every centered subset sum of the current points. -/
def Tracks (m : BitVec 110) (a : V) (X : Finset V) : Prop :=
  ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

def UniqueSums (a : V) (X : Finset V) : Prop :=
  ∀ ⦃S T : Finset V⦄, S ⊆ X → T ⊆ X → centeredSum a S = centeredSum a T → S = T

theorem rotate_at (m : BitVec 110) (d z : V) :
    (m.rotateLeft d.val).getLsbD z.val = m.getLsbD (z - d).val := by
  rw [BitVec.getLsbD_rotateLeft_of_le d.val_lt]
  by_cases h : z.val < d.val
  · have hd : d ≠ 0 := by intro hd; simp [hd] at h
    let _ : NeZero d := ⟨hd⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
    have hz := z.val_lt
    have hd' := d.val_lt
    simp [h, Nat.add_comm, Nat.mod_eq_of_lt (show 110 - d.val + z.val < 110 by omega)]
  · simp [h, z.val_lt, ZMod.val_sub (le_of_not_gt h)]

private theorem split_subset {X S : Finset V} {x : V} (hS : S ⊆ insert x X) :
    S ⊆ X ∨ ∃ T ⊆ X, S = insert x T := by
  have h := mem_powerset.mpr hS
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨T, ht, hT⟩
  · exact Or.inl (mem_powerset.mp h)
  · exact Or.inr ⟨T, mem_powerset.mp ht, hT.symm⟩

private theorem centered_insert {a x : V} {S X : Finset V} (hx : x ∉ X) (hS : S ⊆ X) :
    centeredSum a (insert x S) = (x-a) + centeredSum a S := by
  have hxS : x ∉ S := fun h => hx (hS h)
  exact sum_insert hxS

theorem tracks_empty (a : V) : Tracks (1#110) a ∅ := by
  intro z
  simp [centeredSum]
  exact eq_comm

theorem tracks_insert {m : BitVec 110} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    Tracks (m ||| m.rotateLeft (x-a).val) a (insert x X) := by
  intro z
  rw [BitVec.getLsbD_or, Bool.or_eq_true, rotate_at, hm, hm]
  constructor
  · rintro (⟨S, hS, hs⟩ | ⟨S, hS, hs⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), hs⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, ?_⟩
      rw [centered_insert hx hS, hs]
      abel
  · rintro ⟨S, hS, hs⟩
    rcases split_subset hS with hin | ⟨T, hT, rfl⟩
    · exact Or.inl ⟨S, hin, hs⟩
    · rw [centered_insert hx hT] at hs
      exact Or.inr ⟨T, hT, by rw [← hs]; abel⟩

private theorem and_eq_zero_iff (m n : BitVec 110) :
    m &&& n = 0 ↔ ∀ z : V, ¬(m.getLsbD z.val = true ∧ n.getLsbD z.val = true) := by
  constructor
  · rintro he z ⟨hm, hn⟩
    have h := congrArg (fun v : BitVec 110 => v.getLsbD z.val) he
    simp [hm, hn] at h
  · intro h
    refine BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => ?_
    have hr := h (i : V)
    rw [ZMod.val_natCast_of_lt hi] at hr
    simp_all

theorem unique_insert_iff {m : BitVec 110} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔
      UniqueSums a X ∧ m &&& m.rotateLeft (x-a).val = 0 := by
  rw [and_eq_zero_iff]
  have hmask : ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z := hm
  simp only [rotate_at, hmask]
  constructor
  · intro hi
    refine ⟨fun _ _ hS hT => hi (hS.trans (subset_insert _ _))
      (hT.trans (subset_insert _ _)), ?_⟩
    rintro z ⟨⟨S, hS, hs⟩, ⟨T, hT, ht⟩⟩
    have he : centeredSum a S = centeredSum a (insert x T) := by
      rw [centered_insert hx hT, hs, ht]; abel
    have eqs := hi (hS.trans (subset_insert _ _)) (insert_subset_insert x hT) he
    exact hx (hS (eqs ▸ mem_insert_self x T))
  · rintro ⟨hi, hdis⟩ S T hS hT he
    have cross {P Q : Finset V} (hP : P ⊆ X) (hQ : Q ⊆ X)
        (eqs : centeredSum a P = centeredSum a (insert x Q)) : False := by
      apply hdis (centeredSum a P)
      refine ⟨⟨P, hP, rfl⟩, ⟨Q, hQ, ?_⟩⟩
      rw [eqs, centered_insert hx hQ]; abel
    rcases split_subset hS with hs | ⟨P, hP, rfl⟩ <;>
      rcases split_subset hT with ht | ⟨Q, hQ, rfl⟩
    · exact hi hs ht he
    · exact (cross hs hQ he).elim
    · exact (cross ht hP he.symm).elim
    · rw [centered_insert hx hP, centered_insert hx hQ] at he
      rw [hi hP hQ (add_left_cancel he)]

/-- Rotation and support update used by the integer-mask search. -/
def rot (s d : ℕ) : ℕ := ((s <<< d) &&& (2^110 - 1)) ||| (s >>> (110-d))

def extendMask (s d : ℕ) : ℕ := s ||| rot s d

def TracksNat (s : ℕ) (a : V) (X : Finset V) : Prop :=
  s < 2^110 ∧ ∀ z : V, s.testBit z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

private theorem tracks_toNat_iff (m : BitVec 110) (a : V) (X : Finset V) :
    TracksNat m.toNat a X ↔ Tracks m a X :=
  ⟨fun h => h.2, fun h => ⟨m.isLt, h⟩⟩

theorem rot_toNat (m : BitVec 110) (d : ℕ) (hd : d < 110) :
    rot m.toNat d = (m.rotateLeft d).toNat := by
  simp only [rot, BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hd, Nat.and_two_pow_sub_one_eq_mod]

theorem tracksNat_empty (a : V) : TracksNat 1 a ∅ :=
  (tracks_toNat_iff (1#110) a ∅).mpr (tracks_empty a)

theorem tracksNat_insert {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    TracksNat (extendMask s (x-a).val) a (insert x X) := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  have hu := (tracks_toNat_iff _ _ _).mpr (tracks_insert hm hx)
  simpa only [BitVec.toNat_or, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT,
    extendMask] using hu

theorem unique_insert_nat_iff {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔ UniqueSums a X ∧ s &&& rot s (x-a).val = 0 := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  rw [unique_insert_iff hm hx]
  apply and_congr_right
  intro _
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT]
  rfl

theorem unique_of_no_collision {A X : Finset V} {a : V}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : X ⊆ A.erase a) : UniqueSums a X := by
  intro S T hS hT he
  by_contra hne
  exact hn ⟨a, ha, S, hS.trans hX, T, hT.trans hX, hne, he⟩

theorem no_overlap_of_no_collision {A X : Finset V} {a x : V} {s : ℕ}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : insert x X ⊆ A.erase a)
    (hs : TracksNat s a X) (hx : x ∉ X) : s &&& rot s (x-a).val = 0 :=
  ((unique_insert_nat_iff hs hx).mp (unique_of_no_collision hn ha hX)).2


end Mod110.Bits
end

-- Source module SixDifference
section
namespace Mod110.Differences

open Finset Bits


def Difference (a : V) (X : Finset V) (z : V) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, centeredSum a S - centeredSum a T = z

def TracksD (m : ℕ) (a : V) (X : Finset V) : Prop :=
  m < 2^110 ∧ ∀ z : V, m.testBit z.val = true ↔ Difference a X z

theorem testBit_rot (m : ℕ) (hm : m < 2^110) (d z : V) :
    (rot m d.val).testBit z.val = m.testBit (z-d).val := by
  let v := BitVec.ofNatLT m hm
  change (rot v.toNat d.val).testBit z.val = v.getLsbD (z-d).val
  rw [rot_toNat v d.val d.val_lt]
  exact rotate_at v d z

theorem rot_lt (m : ℕ) (hm : m < 2^110) (d : V) : rot m d.val < 2^110 := by
  let v := BitVec.ofNatLT m hm
  change rot v.toNat d.val < 2^110
  rw [rot_toNat v d.val d.val_lt]
  exact BitVec.isLt _

private theorem from_insert {a x : V} {X S : Finset V} (hx : x ∉ X)
    (hs : S ⊆ insert x X) : ∃ U ⊆ X,
      centeredSum a S = centeredSum a U ∨ centeredSum a S = (x-a) + centeredSum a U := by
  have h := mem_powerset.mpr hs
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨U, hu, rfl⟩
  · exact ⟨S, mem_powerset.mp h, Or.inl rfl⟩
  · have sub := mem_powerset.mp hu
    exact ⟨U, sub, Or.inr (sum_insert (fun h => hx (sub h)))⟩

theorem difference_insert {a x z : V} {X : Finset V} (hx : x ∉ X) :
    Difference a (insert x X) z ↔
      (Difference a X z ∨ Difference a X (z-(x-a))) ∨ Difference a X (z-(a-x)) := by
  constructor
  · rintro ⟨S, hS, T, hT, he⟩
    obtain ⟨U, hU, hsu⟩ := from_insert (a := a) hx hS
    obtain ⟨W, hW, htw⟩ := from_insert (a := a) hx hT
    rcases hsu with hs | hs <;> rcases htw with ht | ht
    · exact Or.inl (Or.inl ⟨U, hU, W, hW, by rw [← he, hs, ht]⟩)
    · exact Or.inr ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩
    · exact Or.inl (Or.inr ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩)
    · exact Or.inl (Or.inl ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩)
  · have hi (S : Finset V) (hS : S ⊆ X) :
        centeredSum a (insert x S) = (x-a) + centeredSum a S :=
      sum_insert (fun h => hx (hS h))
    rintro ((⟨S, hS, T, hT, he⟩ | ⟨S, hS, T, hT, he⟩) | ⟨S, hS, T, hT, he⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
      rw [hi S hS]
      linear_combination he
    · refine ⟨S, hS.trans (subset_insert _ _), insert x T, insert_subset_insert _ hT, ?_⟩
      rw [hi T hT]
      linear_combination he

theorem tracksD_empty (a : V) : TracksD 1 a ∅ := by
  refine ⟨by decide, ?_⟩
  intro z
  simpa [Difference, centeredSum] using (tracksNat_empty a).2 z

theorem tracksD_insert {m : ℕ} {a x : V} {X : Finset V}
    (hm : TracksD m a X) (hx : x ∉ X) :
    TracksD (m ||| rot m (x-a).val ||| rot m (a-x).val) a (insert x X) := by
  refine ⟨Nat.or_lt_two_pow (Nat.or_lt_two_pow hm.1 (rot_lt m hm.1 _)) (rot_lt m hm.1 _), ?_⟩
  intro z
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_rot _ hm.1, hm.2]
  exact (difference_insert hx).symm

theorem differenceBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    m.testBit (b-a).val = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨S, hS, T, hT, he⟩ := (hm.2 _).mp h
  have eqs : centeredSum a S = centeredSum a (insert b T) := by
    have hi : centeredSum a (insert b T) = (b-a) + centeredSum a T :=
      sum_insert (fun h => hb (hT h))
    rw [hi]
    linear_combination he
  have sets := unique_of_no_collision hn ha hX
    (hS.trans (subset_insert _ _)) (insert_subset_insert _ hT) eqs
  exact hb (hS (sets ▸ mem_insert_self b T))

/-- Test the globally indexed candidate bit removed by the rotated difference mask. -/
theorem candidateBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    (rot m a.val).testBit b.val = false := by
  rw [testBit_rot m hm.1]
  exact differenceBit_false hn ha hX hm hb


end Mod110.Differences
end

-- Source module Basic
section
/-!
The finite problem and its earlier numerical evidence are described in parent-board
notes 596467 and 610354. The present definitions isolate the centered collision
needed by the registered modulus-330 child.
-/

namespace Mod330

abbrev V := ZMod 330

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

def Bad (A : Finset V) : Prop :=
  A.card = 9 ∧ 0 ∈ A ∧ AddSubgroup.closure (A : Set V) = ⊤ ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) ∧ ¬ Collision A

def CapacityViolation (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 330 ∧ ∃ r < d,
    330 / d < ((A.erase a).powerset.filter fun S => (centeredSum a S).val % d = r).card

theorem collision_violation {A : Finset V} (h : Collision A) : CapacityViolation A := by
  rcases h with ⟨a, ha, s, hs, t, ht, hne, heq⟩
  refine ⟨a, ha, 330, by decide, by decide, (centeredSum a s).val, (centeredSum a s).val_lt, ?_⟩
  have hs' : s ∈ (A.erase a).powerset.filter
      (fun u => (centeredSum a u).val % 330 = (centeredSum a s).val) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,
      Nat.mod_eq_of_lt (centeredSum a s).val_lt⟩
  have ht' : t ∈ (A.erase a).powerset.filter
      (fun u => (centeredSum a u).val % 330 = (centeredSum a s).val) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,
      by rw [← heq]; exact Nat.mod_eq_of_lt (centeredSum a s).val_lt⟩
  exact Finset.one_lt_card.mpr ⟨s, hs', t, ht', hne⟩

end Mod330
end

-- Source module SixEmbedding
section
namespace Mod330

/-- Multiplication by three identifies the additive group modulo 110 with
the subgroup of multiples of three modulo 330. -/
def sixEmbed : ZMod 110 →+ V where
  toFun x := ((3 * x.val : ℕ) : V)
  map_zero' := by simp
  map_add' x y := by
    change ((3 * (x + y).val : ℕ) : V) = ((3 * x.val : ℕ) : V) + ((3 * y.val : ℕ) : V)
    rw [← Nat.cast_add, ← Nat.mul_add, ZMod.val_add]
    apply ZMod.val_injective 330
    have reduce (n : ℕ) : (3 * n) % 330 = 3 * (n % 110) := Nat.mul_mod_mul_left 3 n 110
    simp only [ZMod.val_natCast, reduce, Nat.mod_mod]

@[simp] theorem sixEmbed_val (x : ZMod 110) : (sixEmbed x).val = 3 * x.val := by
  change (((3 * x.val : ℕ) : V)).val = 3 * x.val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := x.val_lt; omega)]

theorem sixEmbed_injective : Function.Injective sixEmbed := by
  intro x y h
  apply ZMod.val_injective 110
  have h' := congrArg ZMod.val h
  rw [sixEmbed_val, sixEmbed_val] at h'
  omega

theorem mem_sixEmbed_range (y : V) : (∃ x, sixEmbed x = y) ↔ y.val % 3 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    simp
  · intro h
    refine ⟨((y.val / 3 : ℕ) : ZMod 110), ZMod.val_injective 330 ?_⟩
    rw [sixEmbed_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := y.val_lt; omega)]
    omega

@[simp] theorem sixEmbed_one : sixEmbed 1 = (3 : V) := by rfl

end Mod330
end

-- Source module GridArithmetic
section
namespace Mod330

/-- Reading a difference modulo a divisor of 330 tests equality of the two coordinates. -/
theorem grid_sub_mod_iff (x y : V) {d : ℕ} [NeZero d] (hd : d ∣ 330) :
    (y-x).val % d = 0 ↔ x.val % d = y.val % d := by
  let f := ZMod.castHom hd (ZMod d)
  have v (a : V) : (f a).val = a.val % d := by
    dsimp only [f]
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
  rw [← v, ← v, ← v, map_sub]
  rw [← ZMod.val_zero (n := d)]
  rw [(ZMod.val_injective d).eq_iff, (ZMod.val_injective d).eq_iff, sub_eq_zero, eq_comm]

private theorem odd_gcd_5_or_11 : ∀ k : Fin 330, k.val % 2 = 1 →
    5 ≤ k.val.gcd 330 → k.val % 5 = 0 ∨ k.val % 11 = 0 := by
  decide +kernel

/-- Opposite parity and a gcd of at least five force agreement in one grid coordinate. -/
theorem grid_cross_agree (x y : V) (hpar : x.val % 2 ≠ y.val % 2)
    (hmin : 5 ≤ (y-x).val.gcd 330) :
    x.val % 5 = y.val % 5 ∨ x.val % 11 = y.val % 11 := by
  have hodd : (y-x).val % 2 ≠ 0 := fun h => hpar ((grid_sub_mod_iff x y (by decide)).mp h)
  exact (odd_gcd_5_or_11 ⟨_, (y-x).val_lt⟩ (by change (y-x).val % 2 = 1; omega) hmin).imp
    (grid_sub_mod_iff x y (by decide)).mp (grid_sub_mod_iff x y (by decide)).mp

/-- One common grid cell fixes the residue modulo 55. -/
theorem grid_same_55 (x y : V) (h5 : x.val % 5 = y.val % 5)
    (h11 : x.val % 11 = y.val % 11) : x.val % 55 = y.val % 55 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 11)).mp ⟨h5, h11⟩

/-- Adding agreement of parity fixes the residue modulo 110. -/
theorem grid_same_110 (x y : V) (h2 : x.val % 2 = y.val % 2)
    (h5 : x.val % 5 = y.val % 5) (h11 : x.val % 11 = y.val % 11) :
    x.val % 110 = y.val % 110 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 55)).mp
    ⟨h2, grid_same_55 x y h5 h11⟩

end Mod330
end

-- Source module SixMultipleLift
section
namespace Mod330

/-- All centered subset sums at each center of the smaller cyclic group are distinct. -/
def InternalUnique (B : Finset (ZMod 110)) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a,
    (∑ x ∈ S, (x-a)) = (∑ x ∈ T, (x-a)) → S = T

/-- The residue is a difference of two subset sums at the indicated center. -/
def SameDifference (a : ZMod 110) (B : Finset (ZMod 110)) (d : ZMod 110) : Prop :=
  ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, (∑ x ∈ S, (x-a)) - (∑ x ∈ T, (x-a)) = d

private def sixEmbedding : ZMod 110 ↪ V := ⟨sixEmbed, sixEmbed_injective⟩

private theorem six_centered_map (a : ZMod 110) (S : Finset (ZMod 110)) :
    centeredSum (sixEmbed a) (S.map sixEmbedding) = sixEmbed (∑ x ∈ S, (x-a)) := by
  simp only [centeredSum, Finset.sum_map, map_sum, map_sub] <;> rfl

private theorem six_subset_map {A : Finset V} {B S : Finset (ZMod 110)} {a : ZMod 110}
    (hB : ∀ x ∈ B, sixEmbed x ∈ A) (hS : S ⊆ B.erase a) :
    S.map sixEmbedding ⊆ A.erase (sixEmbed a) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (hS hx)
  exact Finset.mem_erase.mpr ⟨fun e => hne (sixEmbed_injective e), hB x hmem⟩

private theorem six_unique {A : Finset V} {B : Finset (ZMod 110)} (hA : Bad A)
    (hB : ∀ x ∈ B, sixEmbed x ∈ A) : InternalUnique B := by
  intro a ha S hS T hT hsum
  by_contra hST
  apply hA.2.2.2.2
  refine ⟨sixEmbed a, hB a ha, S.map sixEmbedding, six_subset_map hB hS,
    T.map sixEmbedding, six_subset_map hB hT, fun eq => hST (Finset.map_inj.mp eq), ?_⟩
  rw [six_centered_map, six_centered_map, hsum]

private theorem six_outside_pair {A : Finset V} (hthree : (A.filter fun x => x.val % 3 ≠ 0).card = 3) :
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ u.val % 3 ≠ 0 ∧ v.val % 3 ≠ 0 ∧ u.val % 3 = v.val % 3 := by
  let O := A.filter fun x => x.val % 3 ≠ 0
  have small : ({1,2} : Finset ℕ).card < O.card := by rw [show O.card = 3 from hthree]; decide
  have hits : Set.MapsTo (fun x : V => x.val % 3) (O : Set V) (({1,2} : Finset ℕ) : Set ℕ) := by
    intro x hx
    have ho := (Finset.mem_filter.mp hx).2
    change x.val % 3 ∈ ({1,2} : Finset ℕ)
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨u, hu, v, hv, huv, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to small hits
  obtain ⟨huA, huo⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvA, hvo⟩ := Finset.mem_filter.mp hv
  exact ⟨u, huA, v, hvA, huv, huo, hvo, heq⟩

private theorem outside_ne_embedding {u : V} (ho : u.val % 3 ≠ 0) (x : ZMod 110) :
    u ≠ sixEmbed x := fun e => ho ((mem_sixEmbed_range u).mp ⟨x, e.symm⟩)

private theorem outside_not_six_map {u : V} (ho : u.val % 3 ≠ 0) (S : Finset (ZMod 110)) :
    u ∉ S.map sixEmbedding := by
  intro hu
  obtain ⟨x, _, he⟩ := Finset.mem_map.mp hu
  exact outside_ne_embedding ho x he.symm

private theorem missing_six_difference {A : Finset V} {B : Finset (ZMod 110)} (hA : Bad A)
    (hB : ∀ x ∈ B, sixEmbed x ∈ A) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (huv : u ≠ v) (huo : u.val % 3 ≠ 0) (hvo : v.val % 3 ≠ 0)
    {d : ZMod 110} (hd : sixEmbed d = u-v) :
    ∀ a ∈ B, ¬ SameDifference a B d := by
  rintro a ha ⟨S, hS, T, hT, hdiff⟩
  have diff : centeredSum (sixEmbed a) (S.map sixEmbedding) -
      centeredSum (sixEmbed a) (T.map sixEmbedding) = u-v := by
    rw [six_centered_map, six_centered_map, ← map_sub, hdiff, hd]
  apply hA.2.2.2.2
  refine ⟨sixEmbed a, hB a ha, insert v (S.map sixEmbedding),
    Finset.insert_subset (Finset.mem_erase.mpr ⟨outside_ne_embedding hvo a, hv⟩) (six_subset_map hB hS),
    insert u (T.map sixEmbedding),
    Finset.insert_subset (Finset.mem_erase.mpr ⟨outside_ne_embedding huo a, hu⟩) (six_subset_map hB hT),
    ?_, ?_⟩
  · intro eq
    have hv' : v ∈ insert u (T.map sixEmbedding) := eq ▸ Finset.mem_insert_self v (S.map sixEmbedding)
    exact (Finset.mem_insert.mp hv').elim huv.symm (outside_not_six_map hvo T)
  · simp only [centeredSum, Finset.sum_insert (outside_not_six_map hvo S),
      Finset.sum_insert (outside_not_six_map huo T)]
    change (v-sixEmbed a) + centeredSum (sixEmbed a) (S.map sixEmbedding) =
      (u-sixEmbed a) + centeredSum (sixEmbed a) (T.map sixEmbedding)
    linear_combination diff

/-- In a nine-set with precisely three outsiders, the six multiples become an
internally collision-free six-set after division by three. The difference of one
fixed pair of outsiders gives a nonzero residue absent at all six centers. -/
theorem six_multiple_lift {A : Finset V} (hA : Bad A) (h3 : (3 : V) ∈ A)
    (hthree : (A.filter fun x => x.val % 3 ≠ 0).card = 3) :
    ∃ B : Finset (ZMod 110), B.card = 6 ∧ 0 ∈ B ∧ 1 ∈ B ∧ InternalUnique B ∧
      ∃ d : ZMod 110, d ≠ 0 ∧ ∀ a ∈ B, ¬ SameDifference a B d := by
  let B := Finset.univ.filter fun x : ZMod 110 => sixEmbed x ∈ A
  have memB (x : ZMod 110) : x ∈ B ↔ sixEmbed x ∈ A := by simp [B]
  have sub (x : ZMod 110) (hx : x ∈ B) := (memB x).mp hx
  have image_eq : B.map sixEmbedding = A.filter fun x => x.val % 3 = 0 := by
    ext y
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨sub x hx, (mem_sixEmbed_range _).mp ⟨x, rfl⟩⟩
    · rintro ⟨hy, hy0⟩
      obtain ⟨x, rfl⟩ := (mem_sixEmbed_range y).mpr hy0
      exact ⟨x, (memB x).mpr hy, rfl⟩
  have hcard : B.card = 6 := by
    have cardEq := congrArg Finset.card image_eq
    rw [Finset.card_map] at cardEq
    have count := A.card_filter_add_card_filter_not (fun x => x.val % 3 = 0)
    rw [hthree, hA.1] at count
    omega
  obtain ⟨u, hu, v, hv, huv, huo, hvo, heq⟩ := six_outside_pair hthree
  have hdiff : (u-v).val % 3 = 0 := (grid_sub_mod_iff v u (by decide)).mpr heq.symm
  obtain ⟨d, hd⟩ := (mem_sixEmbed_range (u-v)).mpr hdiff
  refine ⟨B, hcard, (memB 0).mpr (by simpa using hA.2.1),
    (memB 1).mpr (by simpa only [sixEmbed_one] using h3), six_unique hA sub, d, ?_,
    missing_six_difference hA sub hu hv huv huo hvo hd⟩
  intro hz
  rw [hz, map_zero] at hd
  exact huv (sub_eq_zero.mp hd.symm)

end Mod330
end

-- Source module SixSupportBridge
section
namespace Mod110

theorem internalUnique_iff_noCollision {B : Finset V} :
    Mod330.InternalUnique B ↔ ¬ Collision B := by
  constructor
  · rintro h ⟨a, ha, S, hS, T, hT, hne, heq⟩
    exact hne (h a ha S hS T hT heq)
  · intro h a ha S hS T hT heq
    by_contra hne
    exact h ⟨a, ha, S, hS, T, hT, hne, heq⟩

theorem internalUnique_mono {B C : Finset V} (h : Mod330.InternalUnique B) (hC : C ⊆ B) :
    Mod330.InternalUnique C := by
  intro a ha S hS T hT
  exact h a (hC ha) S (hS.trans (Finset.erase_subset_erase a hC))
    T (hT.trans (Finset.erase_subset_erase a hC))

theorem uniqueSums_of_internalUnique {B X : Finset V} {a : V}
    (h : Mod330.InternalUnique B) (ha : a ∈ B) (hX : X ⊆ B.erase a) :
    Bits.UniqueSums a X :=
  Bits.unique_of_no_collision (internalUnique_iff_noCollision.mp h) ha hX

/-- A difference supported on a partial set is also supported on the entire set
with the center removed. -/
theorem sameDifference_of_difference {B X : Finset V} {a d : V}
    (hX : X ⊆ B.erase a) (h : Differences.Difference a X d) : Mod330.SameDifference a B d := by
  obtain ⟨S, hS, T, hT, heq⟩ := h
  exact ⟨S, hS.trans hX, T, hT.trans hX, heq⟩

/-- Every correctly tracked partial difference mask omits a difference absent
from the full centered set. -/
theorem missingDifference_bit_false {m : ℕ} {B X : Finset V} {a d : V}
    (h : ∀ b ∈ B, ¬ Mod330.SameDifference b B d) (ha : a ∈ B)
    (hX : X ⊆ B.erase a) (hm : Differences.TracksD m a X) : m.testBit d.val = false := by
  apply Bool.eq_false_iff.mpr
  exact fun hbit => h a ha (sameDifference_of_difference hX ((hm.2 d).mp hbit))


end Mod110
end

-- Source module SixRows
section
namespace Mod110.Rows

open Finset Differences

def points (rs : List Check.Row) : Finset V :=
  (rs.map (fun r => (r.1 : V))).toFinset

def OK (rs : List Check.Row) : Prop :=
  (rs.map (fun r => (r.1 : V))).Nodup ∧
    ∀ r ∈ rs, r.1 < 110 ∧ TracksD r.2 (r.1 : V) ((points rs).erase (r.1 : V))

theorem row_mem {rs : List Check.Row} {r : Check.Row} (hr : r ∈ rs) :
    (r.1 : V) ∈ points rs :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem gap_val (x a : V) : Check.gap x.val a.val = (x-a).val := by
  have bound : a.val ≤ x.val + 110 := by have := a.val_lt; omega
  have h : ((x.val + 110 - a.val : ℕ) : V) = x-a := by
    rw [Nat.cast_sub bound, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [show ((110 : ℕ) : V) = 0 by decide, add_zero]
  rw [← h, ZMod.val_natCast]
  rfl

private theorem extend_sound {m : ℕ} {a x : V} {X : Finset V}
    (hs : TracksD m a X) (hx : x ∉ X) :
    TracksD (Check.extend m a.val x.val) a (insert x X) := by
  rw [Check.extend, gap_val, gap_val]
  exact tracksD_insert hs hx

private theorem fresh_sound {B : Finset V} {b : V} (hn : ¬ Collision B)
    (hb : b ∈ B) (rs : List Check.Row) {X : Finset V} {m : ℕ}
    (hm : TracksD m b X) (hX : X ⊆ B.erase b)
    (hnodup : (rs.map (fun r => (r.1 : V))).Nodup)
    (hr : ∀ r ∈ rs, r.1 < 110 ∧ (r.1 : V) ∈ B.erase b ∧ (r.1 : V) ∉ X) :
    ∃ k, Check.fresh b.val m rs = some k ∧ TracksD k b (X ∪ points rs) := by
  induction rs generalizing X m with
  | nil => exact ⟨m, rfl, by simpa [points] using hm⟩
  | cons r rs ih =>
    have hh := hr r (by simp)
    have hval : (r.1 : V).val = r.1 := ZMod.val_natCast_of_lt hh.1
    have hd := List.nodup_cons.mp hnodup
    have hin := insert_subset hh.2.1 hX
    have hbit := differenceBit_false hn hb hin hm hh.2.2
    have hext := extend_sound hm hh.2.2
    rw [← gap_val, hval] at hbit
    rw [hval] at hext
    obtain ⟨k, hk, htrack⟩ := ih hext hin hd.2 (by
      intro t ht
      have h := hr t (by simp [ht])
      refine ⟨h.1, h.2.1, ?_⟩
      simp only [mem_insert, not_or]
      exact ⟨fun e => hd.1 (List.mem_map.mpr ⟨t, ht, e⟩), h.2.2⟩)
    refine ⟨k, by simpa only [Check.fresh, hbit, Bool.false_eq_true, if_false] using hk, ?_⟩
    have heq : X ∪ points (r :: rs) = insert (r.1 : V) X ∪ points rs := by
      ext z
      simp [points, or_left_comm]
    rwa [heq]

/-- The implementation of a successful step tracks exactly the differences of the
enlarged point set. Internal uniqueness of the ambient set ensures success. -/
theorem next_sound {B : Finset V} {rs : List Check.Row} {b : V}
    (hU : Mod330.InternalUnique B) (hr : OK rs) (hsub : points rs ⊆ B)
    (hb : b ∈ B) (hf : b ∉ points rs) :
    ∃ ts, Check.next rs b.val = some ts ∧ OK ts ∧ points ts = insert b (points rs) := by
  have hn := internalUnique_iff_noCollision.mp hU
  obtain ⟨m, hm, ht⟩ := fresh_sound hn hb rs (tracksD_empty b)
    (empty_subset _) hr.1 (by
      intro r hrmem
      have ha := row_mem hrmem
      exact ⟨(hr.2 r hrmem).1, mem_erase.mpr ⟨fun e => hf (e ▸ ha), hsub ha⟩, notMem_empty _⟩)
  rw [empty_union] at ht
  let update (r : Check.Row) : Check.Row := (r.1, Check.extend r.2 r.1 b.val)
  let ts : List Check.Row := (b.val, m) :: rs.map update
  have hmap : ts.map (fun r => (r.1 : V)) = b :: rs.map (fun r => (r.1 : V)) := by
    simp [ts, update, List.map_map, Function.comp_def]
  have hpts : points ts = insert b (points rs) := by
    simp only [points, hmap, List.toFinset_cons]
  refine ⟨ts, ?_, ⟨?_, ?_⟩, hpts⟩
  · simp only [Check.next, hm]
    rfl
  · rw [hmap, List.nodup_cons]
    exact ⟨fun h => hf (List.mem_toFinset.mpr h), hr.1⟩
  · intro r hrt
    change r ∈ (b.val, m) :: rs.map update at hrt
    rcases List.mem_cons.mp hrt with hnew | hold
    · subst r
      exact ⟨b.val_lt, by simpa [hpts, hf] using ht⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hold
      obtain ⟨hbound, htrack⟩ := hr.2 q hq
      have hval := ZMod.val_natCast_of_lt hbound
      have hne : b ≠ (q.1 : V) := fun e => hf (e ▸ row_mem hq)
      have hext := extend_sound htrack (fun h => hf (mem_erase.mp h).2)
      rw [hval] at hext
      refine ⟨hbound, ?_⟩
      change TracksD (Check.extend q.2 q.1 b.val) (q.1 : V) ((points ts).erase (q.1 : V))
      rwa [hpts, erase_insert_of_ne hne]

end Mod110.Rows
end

-- Source module SixBaseRows
section
namespace Mod110.Rows

open Differences

theorem base_points : points Check.base = ({0, 1} : Finset V) := by
  decide

/-- Both seed masks contain the three differences 0, 1, and −1. -/
theorem base_ok : OK Check.base := by
  refine ⟨by decide, ?_⟩
  intro r hr
  simp only [Check.base, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · change 0 < 110 ∧ TracksD _ 0 ((points Check.base).erase 0)
    rw [base_points, show ({0, 1} : Finset V).erase 0 = {1} by decide]
    refine ⟨by decide, ?_⟩
    have hm := tracksD_insert (tracksD_empty (0 : V)) (Finset.notMem_empty (1 : V))
    convert hm using 1 <;> decide
  · change 1 < 110 ∧ TracksD _ 1 ((points Check.base).erase 1)
    rw [base_points, show ({0, 1} : Finset V).erase 1 = {0} by decide]
    refine ⟨by decide, ?_⟩
    have hm := tracksD_insert (tracksD_empty (1 : V)) (Finset.notMem_empty (0 : V))
    convert hm using 1 <;> decide


end Mod110.Rows
end

-- Source module SixPools
section
namespace Mod110.Pools

private theorem bit_le_log {m x : ℕ} (hm : m ≠ 0) (hx : m.testBit x = true) :
    x ≤ m.log2 := by
  apply (Nat.le_log2 hm).mpr
  exact le_of_not_gt (fun h => by simp [Nat.testBit_lt_two_pow h] at hx)

/-- The descending set-bit iterator enumerates every bit of a bounded mask. -/
theorem mem_members {m x k : ℕ} (hm : m < 2^k) (hbit : m.testBit x = true) :
    x ∈ Check.members k m := by
  induction k generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this] at hbit
  | succ k ih =>
    have hne : m ≠ 0 := fun e => by simp [e] at hbit
    have hi := (Nat.log2_lt hne).mpr hm
    have hx := bit_le_log hne hbit
    rw [Check.members, if_neg hne, List.mem_cons]
    rcases lt_or_eq_of_le hx with hlt | heq
    · right
      apply ih
      · have hmod := Nat.mod_lt m (Nat.two_pow_pos m.log2)
        exact hmod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · simpa [Nat.testBit_mod_two_pow, hlt] using hbit
    · exact Or.inl heq

private theorem fold_or_false {α : Type*} (rows : List α) (f : α → ℕ) (j : ℕ)
    (h : ∀ r ∈ rows, (f r).testBit j = false) :
    (rows.foldl (fun m r => m ||| f r) 0).testBit j = false := by
  apply List.foldlRecOn (motive := fun m : ℕ => m.testBit j = false)
  · simp
  · intro m hm r hr
    simp only [Nat.testBit_or, hm, h r hr, Bool.false_or]

private theorem full_bit {y : ℕ} (hy : y < 110) : Check.full.testBit y = true :=
  (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true hy)

private theorem forbidden_false {rs : List Check.Row} {y : ℕ}
    (h : ∀ r ∈ rs, (Check.rot r.2 r.1).testBit y = false) :
    (Check.forbidden rs).testBit y = false :=
  fold_or_false rs (fun r => Check.rot r.2 r.1) y h

theorem pool_bound_after (p b : ℕ) (rs : List Check.Row) (hp : p < 2^110) :
    Check.after p b rs < 2^110 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hp

theorem initial_bound : Check.initialPool < 2^110 := by decide

/-- The order cutoff and row exclusions retain larger, admissible candidates. -/
theorem after_hit {p b y : ℕ} (rs : List Check.Row) (hy : y < 110) (hby : b < y)
    (hp : p.testBit y = true) (hforb : ∀ r ∈ rs, (Check.rot r.2 r.1).testBit y = false) :
    (Check.after p b rs).testBit y = true := by
  simp only [Check.after, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_two_pow_sub_one, full_bit hy, forbidden_false hforb, hp,
    decide_eq_false (show ¬ y < b + 1 by omega)]
  rfl

theorem initial_hit {y : ℕ} (hy : y < 110)
    (hforb : ∀ r ∈ Check.base, (Check.rot r.2 r.1).testBit y = false) :
    Check.initialPool.testBit y = true := by
  rw [Check.initialPool, Nat.testBit_xor, full_bit hy, forbidden_false hforb]
  rfl

/-- A residue missing at every anchor is missing from the union mask. -/
theorem union_not_full {rs : List Check.Row} {d : ℕ} (hd : d < 110)
    (h : ∀ r ∈ rs, r.2.testBit d = false) : Check.unionRows rs ≠ Check.full := by
  have hmiss : (Check.unionRows rs).testBit d = false := fold_or_false rs Prod.snd d h
  intro hfull
  rw [hfull, full_bit hd] at hmiss
  contradiction


end Mod110.Pools
end

-- Source module SixOrdered
section
namespace Mod110.Ordered

/-- Extend a partial set by the least unused residue, leaving only larger residues. -/
theorem exists_next_by_val {A W : Finset (ZMod 110)} (hin : W ⊆ A)
    (hcard : W.card < A.card) :
    ∃ x ∈ A, x ∉ W ∧ insert x W ⊆ A ∧ (insert x W).card = W.card + 1 ∧
      ∀ y ∈ A, y ∉ insert x W → x.val < y.val := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (A \ W) ZMod.val
    (Finset.sdiff_nonempty_of_card_lt_card hcard)
  obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.mp hx
  refine ⟨x, hxA, hxW, Finset.insert_subset hxA hin, Finset.card_insert_of_notMem hxW, ?_⟩
  intro y hy hyout
  have hnot : y ∉ W := fun h => hyout (Finset.mem_insert_of_mem h)
  have hne : x.val ≠ y.val := fun h =>
    hyout ((ZMod.val_injective 110 h) ▸ Finset.mem_insert_self x W)
  exact lt_of_le_of_ne (hmin y (Finset.mem_sdiff.mpr ⟨hy, hnot⟩)) hne

/-- The four residues outside the prescribed seeds have strictly increasing natural
representatives in the range from 2 through 109. -/
theorem exists_tail_four {B : Finset (ZMod 110)} (hcard : B.card = 6)
    (h0 : 0 ∈ B) (h1 : 1 ∈ B) :
    ∃ a b c d : ℕ, 2 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < 110 ∧
      B = {0, 1, (a : ZMod 110), (b : ZMod 110), (c : ZMod 110), (d : ZMod 110)} := by
  classical
  let T := (B.erase 0).erase 1
  let N := T.image ZMod.val
  have h1' : (1 : ZMod 110) ∈ B.erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, h1⟩
  have hN : N.card = 4 := by
    rw [show N.card = T.card from Finset.card_image_of_injective _ (ZMod.val_injective 110)]
    dsimp only [T]
    rw [Finset.card_erase_of_mem h1', Finset.card_erase_of_mem h0, hcard]
  let f := N.orderEmbOfFin hN
  have member (i : Fin 4) : (f i : ZMod 110) ∈ T ∧ f i < 110 := by
    have hi : f i ∈ N := Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨w, hw, hwval⟩ := Finset.mem_image.mp hi
    rw [← hwval, ZMod.natCast_zmod_val]
    exact ⟨hw, w.val_lt⟩
  have bounds (i : Fin 4) : 2 ≤ f i := by
    obtain ⟨ht, _⟩ := member i
    have hn1 := (Finset.mem_erase.mp ht).1
    have hn0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    by_contra! low
    rcases (show f i = 0 ∨ f i = 1 by omega) with h | h
    · exact hn0 (by simp [h])
    · exact hn1 (by simp [h])
  refine ⟨f 0, f 1, f 2, f 3, bounds 0,
    f.strictMono (by decide : (0 : Fin 4) < 1), f.strictMono (by decide : (1 : Fin 4) < 2),
    f.strictMono (by decide : (2 : Fin 4) < 3), (member 3).2, ?_⟩
  have fInB (i : Fin 4) : (f i : ZMod 110) ∈ B :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (member i).1)
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    by_cases hw1 : w = 1
    · exact Or.inr (Or.inl hw1)
    have ht : w ∈ T := Finset.mem_erase.mpr ⟨hw1, Finset.mem_erase.mpr ⟨hw0, hw⟩⟩
    have hrange : w.val ∈ Set.range f := by
      dsimp only [f]
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨w, ht, rfl⟩
    obtain ⟨i, hi⟩ := hrange
    have hwf : w = (f i : ZMod 110) := by rw [hi, ZMod.natCast_zmod_val]
    right; right
    fin_cases i
    · exact Or.inl hwf
    · exact Or.inr (Or.inl hwf)
    · exact Or.inr (Or.inr (Or.inl hwf))
    · exact Or.inr (Or.inr (Or.inr hwf))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [h0, h1, fInB 0, fInB 1, fInB 2, fInB 3]

end Mod110.Ordered
end

-- Source module SixSemantics
section
namespace Mod110.Check

/-- For a valid extension, no old center can forbid the next point. -/
private theorem forbidden_clear {B : Finset V} {rs : List Row} {y : V}
    (hU : Mod330.InternalUnique B) (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B)
    (hy : y ∈ B) (hf : y ∉ Rows.points rs) :
    ∀ r ∈ rs, (rot r.2 r.1).testBit y.val = false := by
  intro r h
  obtain ⟨hb, hm⟩ := hr.2 r h
  have ha := Rows.row_mem h
  have hya : y ≠ (r.1 : V) := fun e => hf (e ▸ ha)
  have hnew : insert y ((Rows.points rs).erase (r.1 : V)) ⊆ B.erase (r.1 : V) :=
    Finset.insert_subset (Finset.mem_erase.mpr ⟨hya, hy⟩) (Finset.erase_subset_erase _ hsub)
  have hrow := Differences.candidateBit_false (internalUnique_iff_noCollision.mp hU)
    (hsub ha) hnew hm (fun e => hf (Finset.mem_erase.mp e).2)
  have hval : (r.1 : V).val = r.1 := ZMod.val_natCast_of_lt hb
  simpa only [hval, show rot = Bits.rot from rfl] using hrow

private theorem rows_missing {B : Finset V} {d : V} {rs : List Row}
    (hm : ∀ a ∈ B, ¬ Mod330.SameDifference a B d)
    (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B) : unionRows rs ≠ full := by
  apply Pools.union_not_full d.val_lt
  intro r h
  exact missingDifference_bit_false hm (hsub (Rows.row_mem h))
    (Finset.erase_subset_erase _ hsub) (hr.2 r h).2

/-- Along the path formed by repeatedly taking the least missing element of B,
every computed row tracks its center and every remaining point stays in the pool. -/
private theorem covered_excludes {B : Finset V} {d : V} (hcard : B.card = 6)
    (hU : Mod330.InternalUnique B) (hmissing : ∀ a ∈ B, ¬ Mod330.SameDifference a B d) :
    ∀ (n : ℕ) (rs : List Row) (pool : ℕ), Rows.OK rs → Rows.points rs ⊆ B →
      (Rows.points rs).card + n = 6 → pool < 2^110 →
      (∀ y ∈ B, y ∉ Rows.points rs → pool.testBit y.val = true) →
      covered n rs pool = true → False := by
  intro n
  induction n with
  | zero =>
    intro rs pool hr hsub _ _ _ hc
    exact rows_missing hmissing hr hsub (beq_iff_eq.mp hc)
  | succ n ih =>
    intro rs pool hr hsub count hp choices hc
    have hlt : (Rows.points rs).card < B.card := by omega
    obtain ⟨b, hb, hnew, hsub', hcount', hleast⟩ := Ordered.exists_next_by_val hsub hlt
    have hchoice := Pools.mem_members hp (choices b hb hnew)
    obtain ⟨ts, hnext, hrows', hpts⟩ := Rows.next_sound hU hr hsub hb hnew
    simp only [covered, Bool.or_eq_true, beq_iff_eq] at hc
    have hbranch := List.all_eq_true.mp (hc.resolve_left (rows_missing hmissing hr hsub))
      b.val hchoice
    rw [hnext] at hbranch
    have hsubts : Rows.points ts ⊆ B := by simpa only [hpts] using hsub'
    apply ih ts (after pool b.val ts) hrows' hsubts
    · rw [hpts, hcount']
      omega
    · exact Pools.pool_bound_after pool b.val ts hp
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpts] using hf
      exact Pools.after_hit ts y.val_lt (hleast y hy fresh)
        (choices y hy (fun e => fresh (Finset.mem_insert_of_mem e)))
        (forbidden_clear hU hrows' hsubts hy hf)
    · exact hbranch

/-- A passing executable certificate rules out six residues containing 0 and 1
with unique centered subset sums and a difference missed at every center. -/
theorem verify_sound (hcheck : verify = true) {B : Finset V} (hcard : B.card = 6)
    (h0 : 0 ∈ B) (h1 : 1 ∈ B) (hU : Mod330.InternalUnique B) {d : V}
    (hmissing : ∀ a ∈ B, ¬ Mod330.SameDifference a B d) : False := by
  have hsub : Rows.points base ⊆ B := by
    rw [Rows.base_points]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h1)
  apply covered_excludes hcard hU hmissing 4 base initialPool Rows.base_ok hsub _ Pools.initial_bound _ hcheck
  · rw [Rows.base_points]
    decide
  · intro y hy hf
    exact Pools.initial_hit y.val_lt (forbidden_clear hU Rows.base_ok hsub hy hf)


end Mod110.Check
end

-- Source module SixChildWrapper
section
namespace Mod110.Check

/-- A successful finite calculation rules out a collision-free nine-set in the
three-outsider child of the staged modulus-330 reduction. -/
theorem three_outsiders_of_verify (hcheck : verify = true) :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro A hcard hzero hthree hgen hnon _ _ _ hcount
  change Mod330.Collision A
  by_contra hfree
  have hbad : Mod330.Bad A := ⟨hcard, hzero, hgen, hnon, hfree⟩
  obtain ⟨B, hc, h0, h1, hu, d, _, hmiss⟩ := Mod330.six_multiple_lift hbad hthree hcount
  exact verify_sound hcheck hc h0 h1 hu hmiss

end Mod110.Check
end

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H1_R1.H1 :=
  _root_.Mod110.Check.three_outsiders_of_verify _root_.Mod110.Check.SixClosed.closed
