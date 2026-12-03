import SuffixScan

namespace Mod330.OutsideScan

/-- Choose the required outsiders in order. The other pool is carried through
each choice and is available to the unrestricted continuation. -/
def count (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (finish : σ → List Nat → Nat) : Nat → σ → List Nat → List Nat → Nat
  | 0, s, outside, inside => finish s (outside ++ inside)
  | k+1, s, outside, inside =>
    SuffixScan.scan (fun x tail =>
      let t := advance s x
      let rest := trim t x tail
      if k ≤ rest.length then count advance trim finish k t rest (trim t x inside)
      else 0) outside

/-- A successful path through the outsider-only prefix. The final continuation
receives every admissible later outsider and every admissible inside point. -/
inductive Witness (advance : σ → Nat → σ) (trim : σ → Nat → List Nat → List Nat)
    (finish : σ → List Nat → Nat) : Nat → σ → List Nat → List Nat → Prop
  | endPhase {s outside inside} (success : 0 < finish s (outside ++ inside)) :
    Witness advance trim finish 0 s outside inside
  | choose {k s x pre tail inside}
      (enough : k ≤ (trim (advance s x) x tail).length)
      (rest : Witness advance trim finish k (advance s x) (trim (advance s x) x tail)
        (trim (advance s x) x inside)) :
    Witness advance trim finish (k+1) s (pre ++ x :: tail) inside

theorem positive_of_witness {advance : σ → Nat → σ} {trim : σ → Nat → List Nat → List Nat}
    {finish : σ → List Nat → Nat} {k s outside inside}
    (h : Witness advance trim finish k s outside inside) :
    0 < count advance trim finish k s outside inside := by
  induction h with
  | endPhase h => exact h
  | @choose k s x pre tail inside enough rest ih =>
    simp only [count]
    apply Nat.lt_of_lt_of_le _ (SuffixScan.scan_ge_split _ pre x tail)
    simpa only [if_pos enough] using ih

#print axioms positive_of_witness

end Mod330.OutsideScan
