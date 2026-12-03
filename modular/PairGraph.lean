import DifferenceSupport

namespace Mod330.PairGraph

open Finset Bits Differences

/-- Two fresh members of a collision-free set avoid both the signed difference
and signed sum attached to each prior anchor. -/
theorem pair_bits_false {m : ℕ} {A X : Finset V} {a b c : V}
    (hn : ¬ Collision A) (ha : a ∈ A)
    (hX : insert c (insert b X) ⊆ A.erase a)
    (hm : TracksD m a X) (hb : b ∉ X) (hc : c ∉ insert b X) :
    m.testBit (c-b).val = false ∧ m.testBit (c+b-2*a).val = false := by
  have hu := tracksD_insert hm hb
  have h := differenceBit_false hn ha hX hu hc
  rw [Nat.testBit_or, Nat.testBit_or, testBit_rot _ hm.1,
    testBit_rot _ hm.1] at h
  rw [show c-a-(b-a) = c-b by abel,
    show c-a-(a-b) = c+b-2*a by ring] at h
  simp only [Bool.or_eq_false_iff] at h
  exact ⟨h.1.2, h.2⟩

#print axioms pair_bits_false

end Mod330.PairGraph
