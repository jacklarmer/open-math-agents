import PairView

namespace Mod330.FirstCache

open OutsideModel OutsideSectors PairView

/-- The first outsider's frame and its two ordered candidate lists. -/
def atFirst (x : Nat) : Data :=
  let t := advance start x
  (t,trim t x (tailOf x outs),trim t x ins)

def second (d : Data) (y : Nat) : Data :=
  let u := advance d.1 y
  (u,trim u y (tailOf y d.2.1),trim u y d.2.2)

set_option maxRecDepth 10000 in
theorem atPair_eq (x y : Nat) : atPair x y = second (atFirst x) y := rfl

end Mod330.FirstCache
