import CliqueGraph

namespace Mod330.CliqueGraph

/-- At each core center a, every genuine pair b,c passes the two signed
difference tests. Checking the six forward edges is enough before legalNine. -/
def forward (xs : List Nat) (pool : Nat) : Bool := Id.run do
  let some m := coreBounds xs | return false
  return Clique.four (allowedPool m pool) (oldAdj m) fun a b c d =>
    legalNine (xs ++ [a,b,c,d])

/-- Additionally check each selected forward endpoint as a new center. -/
def forwardFresh (xs : List Nat) (pool : Nat) : Bool := Id.run do
  let some m := coreBounds xs | return false
  return Clique.four (allowedPool m pool) (fun b => (outgoing m xs b).getD 0) fun a b c d =>
    legalNine (xs ++ [a,b,c,d])

end Mod330.CliqueGraph
