import Check130Parts
import ExceptionCheck

namespace Mod130.Except

open Check

def checkedPair (x y : Nat) : Bool :=
  match next (base 1) x with
  | none => true
  | some rx =>
    let p := after (initialPool 1) x rx
    match next rx y with
    | none => true
    | some ry => Except.covered 2 ry (after p y ry)

def checkedFirst (x : Nat) : Bool :=
  match next (base 1) x with
  | none => true
  | some rx => Except.covered 3 rx (after (initialPool 1) x rx)

theorem verify_of_first (h : ∀ x ∈ members 130 (initialPool 1), Except.checkedFirst x = true) :
    Except.verify = true := by
  rw [Except.verify, Except.covered, Bool.or_eq_true_iff]
  apply Or.inr (List.all_eq_true.mpr ?_)
  intro x hx
  exact h x hx

theorem first_of_domain {x : Nat} {ys : List Nat} (he : secondDomain 1 x = ys)
    (h : Every (fun y => Except.checkedPair x y = true) ys) : Except.checkedFirst x = true := by
  cases eqx : next (base 1) x with
  | none => simp [Except.checkedFirst,eqx]
  | some rx =>
    simp only [Except.checkedFirst,eqx]
    change Except.covered (2+1) rx (after (initialPool 1) x rx) = true
    rw [Except.covered, Bool.or_eq_true_iff]
    apply Or.inr (List.all_eq_true.mpr ?_)
    intro y hy
    have h' := fromEvery h y (he ▸ (by simpa only [secondDomain,eqx] using hy))
    cases hn : next rx y <;> simpa only [Except.checkedPair,eqx,hn] using h'

end Mod130.Except
