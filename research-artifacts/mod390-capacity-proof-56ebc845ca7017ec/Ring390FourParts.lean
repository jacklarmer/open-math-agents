import Ring390Four

namespace Ring390.Four

open Check

def secondDomain (x : Nat) : List Nat :=
  match next (base 3) x with
  | none => []
  | some rs => members 390 (eligible 6 (advance startPool x rs))

def pairBranch (x y : Nat) : Bool :=
  match next (base 3) x with
  | none => true
  | some rs =>
    match next rs y with
    | none => true
    | some ts => search 5 ts (advance (advance startPool x rs) y ts)

def Every (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | x :: xs => P x ∧ Every P xs

theorem fromEvery {P : Nat → Prop} {xs : List Nat} (h : Every P xs) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

theorem branch_of_second {x : Nat} {ys : List Nat} (hd : secondDomain x = ys)
    (h : Every (fun y => pairBranch x y = true) ys) : branch x = true := by
  cases hx : next (base 3) x with
  | none => simp [branch,hx]
  | some rs =>
    simp only [branch,hx]
    change search (5+1) rs (advance startPool x rs) = true
    rw [search]
    apply List.all_eq_true.mpr
    intro y hy
    have hy' : y ∈ ys := hd ▸ (by simpa only [secondDomain,hx] using hy)
    have pair := fromEvery h y hy'
    cases hnext : next rs y <;> simpa only [pairBranch,hx,hnext] using pair

end Ring390.Four
