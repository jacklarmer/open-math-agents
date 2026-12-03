import SixCheck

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
