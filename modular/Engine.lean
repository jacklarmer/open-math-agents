import Frontier

namespace Mod330.Engine

abbrev Row := ℕ × ℕ

structure Node where
  rows : List Row
  pool : List ℕ
  deriving Repr

def diff (x a : ℕ) : ℕ := (x + 330 - a) % 330

def rotate (s d : ℕ) : ℕ :=
  ((s <<< d) &&& (2^330-1)) ||| (s >>> (330-d))

def push (s d : ℕ) : Option ℕ :=
  let t := rotate s d
  if s &&& t = 0 then some (s ||| t) else none

def oldRow (b : ℕ) (r : Row) : Option Row :=
  (push r.2 (diff b r.1)).map (fun q => (r.1, q))

/-- The support of the newly introduced anchor, grown from the empty sum. -/
def newRow (b : ℕ) (rows : List Row) : Option ℕ :=
  rows.foldlM (fun s r => push s (diff r.1 b)) 1

def compatible (x y : ℕ) : Bool := Nat.gcd (diff x y) 330 != 1

def choices (s : Node) : List ℕ :=
  if 9 ≤ s.rows.length + s.pool.length then s.pool else []

def advance (s : Node) (b : ℕ) : Option Node := do
  let rest ← s.rows.mapM (oldRow b)
  let m ← newRow b s.rows
  let rows := (b,m) :: rest
  let pool := s.pool.filter (fun y => b < y && compatible b y)
  return ⟨rows, pool⟩

def initial (g : ℕ) : Node :=
  ⟨[(0, 1 ||| (1 <<< g)), (g, 1 ||| (1 <<< (330-g)))],
    (List.range 330).filter fun y =>
      y != 0 && y != g && compatible y 0 && compatible y g⟩

def certificate (g : ℕ) : Bool :=
  Mod330.exhausted choices advance 7 (initial g)

end Mod330.Engine
