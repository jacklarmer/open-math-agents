import CliqueOutsideFirst

namespace Mod330.CliqueGraph

set_option maxRecDepth 3000 in
private theorem outside_bits : ∀ x : Fin 330,
    outsideThree.testBit x.val = decide (x.val % 3 ≠ 0) := by decide +kernel

theorem outsideThree_testBit {x : Nat} (h : x < 330) :
    outsideThree.testBit x = decide (x % 3 ≠ 0) := outside_bits ⟨x,h⟩

end Mod330.CliqueGraph

#print axioms Mod330.CliqueGraph.outsideThree_testBit
