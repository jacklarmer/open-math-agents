import Init

namespace Mod390.Check

abbrev Row := Nat × Nat

def full : Nat := 2^390 - 1
def rot (m d : Nat) : Nat := ((m <<< d) &&& full) ||| (m >>> (390-d))
def gap (a b : Nat) : Nat := (a+390-b)%390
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

def forbidden (rs : List Row) := rs.foldl (fun m r => m ||| rot r.2 r.1) 0

def after (p b : Nat) (rs : List Row) : Nat :=
  p &&& (full ^^^ ((2^(b+1)-1) ||| forbidden rs))

def members : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p =>
    if p = 0 then [] else
    let i := p.log2
    i :: members n (p % 2^i)

def compat : Nat := 919765005030712856721085355831992543759895692124903337577334368513752196342671404169825287925750832346971930971469173

def adj (b : Nat) := rot compat b

def restrictedAfter (p b : Nat) (rs : List Row) := after p b rs &&& adj b

def covered : Nat → List Row → Nat → Bool
  | 0, _, _ => false
  | n+1, rs, pool =>
    (members 390 pool).all (fun b =>
      match next rs b with
      | none => true
      | some t => covered n t (restrictedAfter pool b t))

def base (g : Nat) : List Row := [(0,extend 1 0 g),(g,extend 1 g 0)]
def initialPool (g : Nat) : Nat := full ^^^ forbidden (base g)
def firstPool (g : Nat) := initialPool g &&& adj 0 &&& adj g

def verify (g : Nat) : Bool := covered 7 (base g) (firstPool g)

end Mod390.Check

