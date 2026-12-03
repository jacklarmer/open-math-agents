import AllFacts

namespace Mod330.MergeFacts
open AllFacts

/-- Executable merge with explicit structural fuel. At zero, concatenation
still preserves every supplied fact. -/
def aux (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | k+1, x::xs, y::ys =>
    if le x y then x :: aux le k xs (y::ys) else y :: aux le k (x::xs) ys

def merge (le : α → α → Bool) (xs ys : List α) : List α :=
  aux le (xs.length+ys.length) xs ys

theorem aux_facts (le : α → α → Bool) (P : α → Prop) (k : Nat) (xs ys : List α)
    (hx : Every P xs) (hy : Every P ys) : Every P (aux le k xs ys) := by
  induction k generalizing xs ys with
  | zero => exact AllFacts.append hx hy
  | succ k ih =>
    cases xs with
    | nil => exact hy
    | cons x xs =>
      cases ys with
      | nil => exact hx
      | cons y ys =>
        rw [aux]
        split
        next => exact ⟨hx.1,ih _ _ hx.2 hy⟩
        next => exact ⟨hy.1,ih _ _ hx hy.2⟩

theorem merge_facts (le : α → α → Bool) {P : α → Prop} {xs ys : List α}
    (hx : Every P xs) (hy : Every P ys) : Every P (merge le xs ys) :=
  aux_facts le P _ _ _ hx hy

end Mod330.MergeFacts
