import Init

namespace Mod330.Clique

/-- List the set bits in descending order, stopping as soon as the mask is empty. -/
def members : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, p =>
      if p = 0 then [] else
      let hi := p.log2
      hi :: members k (p % (2^hi))

/-- Keep current candidates strictly above the selected vertex with a forward
edge from it. -/
def neighborsAfter (pool row x : Nat) : Nat :=
  pool &&& (row ^^^ (row % 2^(x+1)))

/-- Search common forward neighborhoods. Only surviving fourth vertices are
passed to the leaf test, in increasing order with the preceding three. -/
def four (pool : Nat) (adj : Nat → Nat) (leaf : Nat → Nat → Nat → Nat → Bool) : Bool :=
  (members 330 pool).any fun a =>
    let pa := neighborsAfter pool (adj a) a
    (members 330 pa).any fun b =>
      let pab := neighborsAfter pa (adj b) b
      (members 330 pab).any fun c =>
        let pabc := neighborsAfter pab (adj c) c
        (members 330 pabc).any (leaf a b c)

end Mod330.Clique
