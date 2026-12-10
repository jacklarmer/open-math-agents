import ThreeOutsideKernel
import ExceptionClosed

namespace Mod390

/-- Every normalized nine-set with precisely three entries outside the multiples
of three has a centered subset-sum collision modulo 390. -/
theorem normalized_three_outside {A : Finset V} (hcard : A.card = 9) (h0 : 0 ∈ A)
    (h3 : 3 ∈ A) (hthree : (A.filter fun x => x.val%3 ≠ 0).card = 3) : Collision A :=
  three_outside_of_checked Mod130.Except.Cert.closed hcard h0 h3 hthree

end Mod390

#print axioms Mod390.normalized_three_outside
