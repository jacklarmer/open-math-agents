import ExtensionCover462

namespace Mod462.ExtensionCover

def exceptional1 : Example := ([0, 2, 9, 20, 42, 240, 336, 416], 0, 2)

theorem twoCenters1 (x : V) (hx : x ∉ exceptional1.1) :
    BlockedAt exceptional1.1.toFinset 0 x ∨ BlockedAt exceptional1.1.toFinset 2 x := by
  exact (sound (r := exceptional1) (by decide +kernel) x hx).imp And.right And.right

#print axioms twoCenters1

def exceptional2 : Example := ([0, 2, 9, 174, 218, 240, 350, 450], 0, 2)

theorem twoCenters2 (x : V) (hx : x ∉ exceptional2.1) :
    BlockedAt exceptional2.1.toFinset 0 x ∨ BlockedAt exceptional2.1.toFinset 2 x := by
  exact (sound (r := exceptional2) (by decide +kernel) x hx).imp And.right And.right

#print axioms twoCenters2

end Mod462.ExtensionCover
