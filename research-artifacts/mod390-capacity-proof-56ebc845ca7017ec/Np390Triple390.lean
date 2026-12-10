import Np390Check390Parts

namespace Mod390.Check.Triples

def rows (g b : Nat) : List Row := (next (base g) b).getD []

def pool (g b : Nat) : Nat :=
  full &&& adj 0 &&& adj g &&& adj b &&& (full ^^^ forbidden (rows g b))

def verifyTriple (g b : Nat) := covered 6 (rows g b) (pool g b)

def first (g b x : Nat) : Bool :=
  match next (rows g b) x with
  | none => true
  | some rx => covered 5 rx (restrictedAfter (pool g b) x rx)

def second (g b x y : Nat) : Bool :=
  match next (rows g b) x with
  | none => true
  | some rx =>
    let p := restrictedAfter (pool g b) x rx
    match next rx y with
    | none => true
    | some ry => covered 4 ry (restrictedAfter p y ry)

def domain (g b x : Nat) : List Nat :=
  match next (rows g b) x with
  | none => []
  | some rx => members 390 (restrictedAfter (pool g b) x rx)

theorem verify_of_first {g b : Nat} (h : ∀ x ∈ members 390 (pool g b), first g b x = true) :
    verifyTriple g b = true := by
  rw [verifyTriple, covered]
  exact List.all_eq_true.mpr h

theorem first_of_domain {g b x : Nat} {ys : List Nat} (he : domain g b x = ys)
    (h : Every (fun y => second g b x y = true) ys) : first g b x = true := by
  cases hx : next (rows g b) x with
  | none => simp [first,hx]
  | some rx =>
    simp only [first,hx]
    rw [covered]
    apply List.all_eq_true.mpr
    intro y hy
    have mem : y ∈ ys := he ▸ (by simpa only [domain,hx] using hy)
    have result := fromEvery h y mem
    cases hn : next rx y <;> simpa only [second,hx,hn] using result

end Mod390.Check.Triples
