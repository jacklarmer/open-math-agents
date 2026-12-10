import Check390

namespace Ring390.Four

open Check

/-- Representatives not divisible by three. -/
def outsideMask : Nat :=
  2161481482773640002502164485493592528735802839979818788641734952461479594322132696397582605982258229438535021182545334

/-- Representatives having nontrivial gcd with 390. -/
def nonunitMask : Nat :=
  1239907526912130003208916474014990543833749351414963786267531556902500828479580563525082790366175029468500631603246973

/-- In the first four steps, the least available further point is an outsider. -/
def eligible (n p : Nat) : Nat := if 4 ≤ n then p &&& outsideMask else p

/-- Outsiders come before multiples of three, and each class is ordered by representative. -/
def cutoff (b : Nat) : Nat :=
  let low := 2^(b+1) - 1
  if b % 3 = 0 then outsideMask ||| low else outsideMask &&& low

def advance (p b : Nat) (ts : List Row) : Nat :=
  (p &&& rot nonunitMask b) &&& (full ^^^ (cutoff b ||| forbidden ts))

def startPool : Nat :=
  (initialPool 3 &&& nonunitMask) &&& rot nonunitMask 3

def search : Nat → List Row → Nat → Bool
  | 0, _, _ => false
  | n+1, rs, p => (members 390 (eligible (n+1) p)).all fun b =>
      match next rs b with
      | none => true
      | some ts => search n ts (advance p b ts)

def branch (b : Nat) : Bool :=
  match next (base 3) b with
  | none => true
  | some ts => search 6 ts (advance startPool b ts)

def verify : Bool := search 7 (base 3) startPool

theorem verify_of_all (h : ∀ b ∈ members 390 (eligible 7 startPool), branch b = true) :
    verify = true := List.all_eq_true.mpr h

end Ring390.Four
