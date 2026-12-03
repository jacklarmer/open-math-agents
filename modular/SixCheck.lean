import Init

namespace Mod110.Check

abbrev Row := Nat × Nat

def full : Nat := 2^110 - 1
def rot (m d : Nat) : Nat := ((m <<< d) &&& full) ||| (m >>> (110-d))
def gap (a b : Nat) : Nat := (a+110-b)%110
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

def unionRows (rs : List Row) := rs.foldl (fun m r => m ||| r.2) 0
def forbidden (rs : List Row) := rs.foldl (fun m r => m ||| rot r.2 r.1) 0

def after (p b : Nat) (rs : List Row) : Nat :=
  p &&& (full ^^^ ((2^(b+1)-1) ||| forbidden rs))

def members : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p =>
    if p = 0 then [] else
    let i := p.log2
    i :: members n (p % 2^i)

def covered : Nat → List Row → Nat → Bool
  | 0, rs, _ => unionRows rs == full
  | n+1, rs, pool =>
    unionRows rs == full || (members 110 pool).all (fun b =>
      match next rs b with
      | none => true
      | some t => covered n t (after pool b t))

def base : List Row := [(0,1 ||| 2 ||| (1 <<< 109)),(1,1 ||| 2 ||| (1 <<< 109))]
def initialPool := full ^^^ forbidden base
def verify := covered 4 base initialPool

end Mod110.Check
