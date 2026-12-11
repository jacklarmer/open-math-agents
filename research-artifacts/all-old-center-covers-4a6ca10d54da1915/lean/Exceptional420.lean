import ExtensionCover420

namespace Mod420.ExtensionCover

def exceptional1 : Example := ([0, 2, 7, 10, 58, 210, 322, 402], 0, 2)

theorem twoCenters1 (x : V) (hx : x ∉ exceptional1.1) :
    BlockedAt exceptional1.1.toFinset 0 x ∨ BlockedAt exceptional1.1.toFinset 2 x := by
  exact (sound (r := exceptional1) (by decide +kernel) x hx).imp And.right And.right

#print axioms twoCenters1

end Mod420.ExtensionCover
