import CliqueKernel

namespace Mod330.CliqueGraph

def full : Nat := 2^330-1
def rot (s d : Nat) : Nat := ((s <<< d) &&& full) ||| (s >>> (330-d))
def step (x a : Nat) : Nat := (x+330-a)%330

/-- This bit is set precisely on the nonzero nonunits modulo 330. -/
def nonunitMask : Nat :=
  1076249342625878665041335358052517101491762199432878171806120147946402433370152378244264936661704572

def rowAux (a : Nat) : Nat → List Nat → Option Nat
  | m, [] => some m
  | m, x::tail =>
    if x == a then rowAux a m tail else
    let d := step x a
    if m.testBit d then none else
    rowAux a (m ||| rot m d ||| rot m (step a x)) tail

def signedRow (a : Nat) (xs : List Nat) : Option Nat := rowAux a 1 xs

structure Masks where
  coordinate : Nat
  difference : Nat
  pairSum : Nat
  deriving Inhabited

def addBounds (m : Masks) (a row : Nat) : Masks :=
  ⟨m.coordinate ||| rot row a, m.difference ||| row, m.pairSum ||| rot row ((2*a)%330)⟩

def boundsAux (xs : List Nat) : Masks → List Nat → Option Masks
  | m, [] => some m
  | m, a::tail => do
    let row ← signedRow a xs
    boundsAux xs (addBounds m a row) tail

def coreBounds (xs : List Nat) : Option Masks := boundsAux xs ⟨0,0,0⟩ xs

def oldAdj (m : Masks) (b : Nat) : Nat :=
  rot nonunitMask b &&& (full ^^^ (rot m.difference b ||| rot m.pairSum (step 0 b)))

def allowedPool (m : Masks) (pool : Nat) : Nat := pool &&& (full ^^^ m.coordinate)

/-- An outgoing edge also checks the candidate b as center against all five
points in the core. The mutual test below enforces the check at both ends. -/
def outgoing (m : Masks) (xs : List Nat) (b : Nat) : Option Nat := do
  let row ← signedRow b xs
  return oldAdj m b &&& (full ^^^ rot row b)

abbrev Rows := List (Nat × Nat)

def buildRows (m : Masks) (xs : List Nat) : List Nat → Rows
  | [] => []
  | b::tail =>
    match outgoing m xs b with
    | none => buildRows m xs tail
    | some row => (b,row) :: buildRows m xs tail

def poolOf : Rows → Nat
  | [] => 0
  | (b,_)::tail => (1 <<< b) ||| poolOf tail

def lookup (v : Nat) : Rows → Nat
  | [] => 0
  | (b,r)::tail => if v == b then r else lookup v tail

def reverseMask (v : Nat) : Rows → Nat
  | [] => 0
  | (b,r)::tail =>
    if r.testBit v then (1 <<< b) ||| reverseMask v tail else reverseMask v tail

def mutualAdj (rows : Rows) (v : Nat) : Nat := lookup v rows &&& reverseMask v rows

/-- Recheck centered subset-sum injectivity on the complete nine points. -/
def legalNine (xs : List Nat) : Bool := xs.all fun a => (signedRow a xs).isSome

/-- Enumerate candidate four-cliques and accept precisely the ones whose nine
points pass every center. A false result excludes any continuation of this core
once coverage of its starting pool has been proved. -/
def board (xs : List Nat) (pool : Nat) : Bool := Id.run do
  let some m := coreBounds xs | return false
  let rows := buildRows m xs (Clique.members 330 (allowedPool m pool))
  return Clique.four (allowedPool m pool &&& poolOf rows) (mutualAdj rows) fun a b c d =>
    legalNine (xs ++ [a,b,c,d])

end Mod330.CliqueGraph
