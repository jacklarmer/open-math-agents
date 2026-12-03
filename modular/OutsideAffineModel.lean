import OutsideModel

namespace Mod330.OutsideAffineModel

/-- The two units mapping each admissible difference 3*i to 3 are stored
in 9-bit fields indexed by i. A zero field contributes no constraint. -/
def tableLo : Nat :=
  2227682811153655575899785635133663251765841228222178035755221891181319657585615473500313571338051222587800020532357805522962334905910844006897877704872682781609508648777838776747491186122290240758126879355245572279818766819354871061537150263715694491443036744798476710802632074727133134385460544000
def tableHi : Nat :=
  6723929012226132556394020982135335178394885950680159117812135339658184360649335466839313361820512084083244199682099360783509288405838771061358985836782738343446909271656736360796470014087220134641923005705482199973584267490598630529061000815975069091880223327876183855886564255960075547616475200000

def code (table d : Nat) : Nat := (table >>> (9*(d/3)))%512

def lower : List Nat → Nat
  | [] => 330
  | y::ys => if y%3 == 0 then lower ys else min y (lower ys)

def testUnit (bound t u : Nat) (xs : List Nat) : Bool :=
  u == 0 || xs.all (fun y =>
    let z := (u*((y+330-t)%330))%330
    z%3 == 0 || decide (bound ≤ z))

def testPair (bound t s : Nat) (xs : List Nat) : Bool :=
  let d := (s+330-t)%330
  d%3 != 0 || (testUnit bound t (code tableLo d) xs && testUnit bound t (code tableHi d) xs)

/-- With the child flag, only changes of origin by a multiple of three are
used. They preserve the outsider count distinguishing the two registered cases. -/
def good (child : Bool) (bound : Nat) (xs : List Nat) : Bool :=
  xs.all fun t => t%2 != 0 || (child && t%3 != 0) ||
    xs.all fun s => testPair bound t s xs

/-- True missing points are in the supplied pool. Its extra elements can only
weaken the affine minimum test. On the ordered three-outsider frontier its
minimum over the core and remaining pool is the first selected outsider. -/
def finish (child : Bool) (board : List Nat → Nat → Bool)
    (s : OutsideModel.Frame) (pool : List Nat) : Nat :=
  let k := min (lower s.points) (lower pool)
  if good child k s.points then
    if board s.points (OutsideModel.mask pool) then 1 else 0
  else 0

def count (child : Bool) (board : List Nat → Nat → Bool) : Nat :=
  OutsideScan.count OutsideModel.advance OutsideModel.trim (finish child board) 3
    OutsideModel.start OutsideModel.outs OutsideModel.ins

end Mod330.OutsideAffineModel
