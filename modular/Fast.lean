import Engine

namespace Mod330.Fast
open Engine

/-- Candidate bits are absolute representatives, while row masks contain
differences of centered subset sums. -/
structure Node where
  rows : List Row
  pool : ℕ

def full : ℕ := 2^330-1
def classMask (d r : ℕ) : ℕ := (full / (2^d-1)) <<< r
def shift (s d : ℕ) : ℕ := Engine.rotate s d
def signed (s plus minus : ℕ) : ℕ := s ||| shift s plus ||| shift s minus

def members : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, p =>
      if p = 0 then [] else
      let hi := p.log2
      hi :: members k (p % (2^hi))

def enough : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, p => p != 0 && enough n (p % 2^p.log2)

def oddMask : ℕ := classMask 2 1
def bases : ℕ :=
  (List.range 330).foldl (fun p n => if Nat.gcd n 330 == 1 then p else p ||| (1 <<< n)) 0

def residueCaps : List (ℕ × ℕ) :=
  [(110,1),(30,2),(55,2),(15,3),(22,3),(11,4),(3,6),(5,7),(6,5),(10,6),(33,4),(66,3)]

def capMask (rows : List Row) (b : ℕ) : ℕ :=
  let count (d : ℕ) := (rows.filter (fun r => r.1 % d == b % d)).length
  let initial := if b%2 == 0 && 4 ≤ count 2 then classMask 2 0 else 0
  residueCaps.foldl (fun ban dt =>
    if dt.2 ≤ count dt.1 then ban ||| classMask dt.1 (b % dt.1) else ban) initial

def allowed (forbid : ℕ) : ℕ := full ^^^ forbid

def rowsMask (rows : List Row) : ℕ :=
  rows.foldl (fun p r => p ||| shift r.2 r.1) 0

def next (s : Node) (b : ℕ) : Option Node := do
  let _ ← Engine.newRow b s.rows
  let rows := s.rows.map (fun r => (r.1, signed r.2 (diff b r.1) (diff r.1 b)))
  let m := s.rows.foldl (fun t r => signed t (diff r.1 b) (diff b r.1)) 1
  let rows := (b,m) :: rows
  let forbidden := (2^(b+1)-1) ||| rowsMask rows ||| capMask rows b
  let pool := s.pool &&& shift bases b &&& allowed forbidden
  return ⟨rows,pool⟩

def choose (s : Node) : List ℕ :=
  let k := s.rows.length
  let odds := (s.rows.filter (fun r => r.1 % 2 == 1)).length
  if enough (9-k) s.pool && enough (5-odds) (s.pool &&& oddMask)
  then members 330 s.pool else []

def start (g : ℕ) : Node :=
  let m := 1 ||| (1 <<< g) ||| (1 <<< (330-g))
  let rows := [(0,m),(g,m)]
  let prefixPool := (List.range 330).foldl (fun p n =>
    if n%2==0 || g ≤ Nat.gcd n 330 then p ||| (1 <<< n) else p) 0
  let forb := rowsMask rows ||| capMask rows 0 ||| capMask rows g
  ⟨rows, prefixPool &&& bases &&& shift bases g &&& allowed forb⟩

def branch (g b : ℕ) : Bool :=
  match next (start g) b with
  | none => true
  | some s => exhausted choose next 6 s

end Mod330.Fast
