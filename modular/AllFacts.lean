import Init

namespace Mod330.AllFacts

/-- A right-nested conjunction for a literal finite list of independently
checked declarations. Looking up a proof never evaluates the predicate. -/
def Every (P : α → Prop) : List α → Prop
  | [] => True
  | x::xs => P x ∧ Every P xs

theorem get {P : α → Prop} {xs : List α} (h : Every P xs) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    intro x hx
    cases List.mem_cons.mp hx with
    | inl e => exact e ▸ h.1
    | inr e => exact ih h.2 x e

theorem append {P : α → Prop} {xs ys : List α} (hx : Every P xs) (hy : Every P ys) :
    Every P (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a as ih => exact ⟨hx.1,ih hx.2⟩

#print axioms get

end Mod330.AllFacts
