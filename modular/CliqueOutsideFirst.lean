import CliqueForward

namespace Mod330.CliqueGraph

/-- Absolute coordinates whose representatives are not multiples of three. -/
def outsideThree : Nat :=
  1874786335528295935176430480386532598874145226479896374079231948351388285028036505620154151734046134

/-- First choose a marked fourth outsider, then three increasing neighbors.
The remaining neighbors may lie on either side of the marked vertex. -/
def firstMarked (marked : Nat) (xs : List Nat) (pool : Nat) : Bool :=
  if pool &&& marked == 0 then false else
  match coreBounds xs with
  | none => false
  | some m =>
    let p := allowedPool m pool
    (Clique.members 330 (p &&& marked)).any fun a =>
      let pa := p &&& oldAdj m a
      (Clique.members 330 pa).any fun b =>
        let pab := Clique.neighborsAfter pa (oldAdj m b) b
        (Clique.members 330 pab).any fun c =>
          let pabc := Clique.neighborsAfter pab (oldAdj m c) c
          (Clique.members 330 pabc).any fun d => legalNine (xs++[a,b,c,d])

end Mod330.CliqueGraph
