import Check130

namespace Mod130.Check

def checkedPair (g x y : Nat) : Bool :=
  match next (base g) x with
  | none => true
  | some rx =>
    let p := after (initialPool g) x rx
    match next rx y with
    | none => true
    | some ry => covered 3 ry (after p y ry)

def checkedFirst (g x : Nat) : Bool :=
  match next (base g) x with
  | none => true
  | some rx => covered 4 rx (after (initialPool g) x rx)

def secondDomain (g x : Nat) : List Nat :=
  match next (base g) x with
  | none => []
  | some r => members 130 (after (initialPool g) x r)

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

theorem verify_of_first {g : Nat} (h : ∀ x ∈ members 130 (initialPool g), checkedFirst g x = true) :
    verify g = true := by
  rw [verify, covered]
  apply List.all_eq_true.mpr
  intro x hx
  exact h x hx

theorem first_of_domain {g x : Nat} {ys : List Nat} (he : secondDomain g x = ys)
    (h : Every (fun y => checkedPair g x y = true) ys) : checkedFirst g x = true := by
  cases eqx : next (base g) x with
  | none => simp [checkedFirst,eqx]
  | some rx =>
    simp only [checkedFirst,eqx]
    change covered (3+1) rx (after (initialPool g) x rx) = true
    rw [covered]
    apply List.all_eq_true.mpr
    intro y hy
    have hy' : y ∈ ys := he ▸ (by simpa only [secondDomain,eqx] using hy)
    have h' := fromEvery h y hy'
    cases hn : next rx y <;> simpa only [checkedPair,eqx,hn] using h'

end Mod130.Check
