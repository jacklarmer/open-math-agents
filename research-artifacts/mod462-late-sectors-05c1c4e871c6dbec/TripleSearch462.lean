import Check462

namespace Mod462.Triples

open Check

def nonunit462 : Nat :=
  5580552354262196233961469891740393910270058425414683801762801074600286427100181825659918068147377898858275046700887519036172559677467779037

def nonunit154 : Nat :=
  4068364299617750572565946262144758865185252432080686165523266535399526869334374824931422325581468833884723677078136134814473313681375845845

def adj (m b : Nat) := rot m b

def after (m p b : Nat) (rs : List Row) := Check.after p b rs &&& adj m b

/-- Visit the available points in increasing order. Fewer than the required
number of remaining candidates certifies that this branch has no full extension. -/
def covered (m : Nat) : Nat → List Row → Nat → Bool
  | 0, _, _ => false
  | n+1, rs, p =>
    let xs := members 462 p
    if xs.length < n+1 then true else xs.all fun x =>
      match next rs x with
      | none => true
      | some ts => covered m n ts (Triples.after m p x ts)

def rows (g b : Nat) : List Row := (next (base g) b).getD []

def pool (m g b : Nat) : Nat :=
  full &&& adj m 0 &&& adj m g &&& adj m b &&& (full ^^^ forbidden (rows g b))

def verifyTriple (m g b : Nat) := covered m 6 (rows g b) (pool m g b)

def first (m g b x : Nat) : Bool :=
  match next (rows g b) x with
  | none => true
  | some rx => covered m 5 rx (Triples.after m (pool m g b) x rx)

def second (m g b x y : Nat) : Bool :=
  match next (rows g b) x with
  | none => true
  | some rx =>
    let p := Triples.after m (pool m g b) x rx
    match next rx y with
    | none => true
    | some ry => covered m 4 ry (Triples.after m p y ry)

def domain (m g b x : Nat) : List Nat :=
  match next (rows g b) x with
  | none => []
  | some rx => members 462 (Triples.after m (pool m g b) x rx)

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

theorem verify_of_first {m g b : Nat}
    (h : ∀ x ∈ members 462 (pool m g b), first m g b x = true) :
    verifyTriple m g b = true := by
  rw [verifyTriple, covered]
  split
  · rfl
  · exact List.all_eq_true.mpr h

theorem first_of_domain {m g b x : Nat} {ys : List Nat} (he : domain m g b x = ys)
    (h : Every (fun y => second m g b x y = true) ys) : first m g b x = true := by
  cases hx : next (rows g b) x with
  | none => simp [first,hx]
  | some rx =>
    simp only [first,hx]
    rw [covered]
    split
    · rfl
    · apply List.all_eq_true.mpr
      intro y hy
      have mem : y ∈ ys := he ▸ (by simpa only [domain,hx] using hy)
      have result := fromEvery h y mem
      cases hn : next rx y with
      | none => rfl
      | some ry => simpa only [second,hx,hn] using result

end Mod462.Triples
