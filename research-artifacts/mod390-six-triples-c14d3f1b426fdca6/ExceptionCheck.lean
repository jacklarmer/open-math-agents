import Check130

namespace Mod130.Except

open Check

def unionRows (rs : List Row) : Nat := rs.foldl (fun m r => m ||| r.2) 0

def shiftedRows (rs : List Row) : Nat :=
  rs.foldl (fun m r => m ||| rot r.2 ((2*r.1)%130)) 0

/-- Either every difference occurs, or all missing differences have one
absolute residue and every residue occurs after shifting each row by twice its center. -/
def leaf (rs : List Row) : Bool :=
  let u := unionRows rs
  let m := (full ^^^ u).log2
  u == full || (((u ||| (1 <<< m) ||| (1 <<< (130-m))) == full) && (shiftedRows rs == full))

def covered : Nat → List Row → Nat → Bool
  | 0, rs, _ => leaf rs
  | n+1, rs, pool =>
    unionRows rs == full || (members 130 pool).all (fun b =>
      match next rs b with
      | none => true
      | some t => covered n t (after pool b t))

def verify := covered 4 (base 1) (initialPool 1)

end Mod130.Except
