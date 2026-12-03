import OutsideScan
import CliqueGraph

namespace Mod330.OutsideModel

structure Frame where
  points : List Nat
  zeroMask : Nat
  threeMask : Nat
  banned : Nat

def limits : List (Nat × Nat) :=
  [(110,1),(30,2),(55,2),(15,3),(22,3),(11,4),(3,6),(5,7),(6,5),(10,6),(33,4),(66,3)]

def classMask (d a : Nat) : Nat := (CliqueGraph.full / (2^d-1)) <<< a

def cap (xs : List Nat) (b : Nat) : Nat :=
  let count (d : Nat) := (xs.filter (fun x => x % d == b % d)).length
  let ini := if b%2 == 0 && 4 ≤ count 2 then classMask 2 0 else 0
  limits.foldl (fun acc p =>
    if p.2 ≤ count p.1 then acc ||| classMask p.1 (b%p.1) else acc) ini

def shift (m d : Nat) : Nat :=
  m ||| CliqueGraph.rot m d ||| CliqueGraph.rot m ((330-d)%330)

def advance (s : Frame) (b : Nat) : Frame :=
  let xs := b :: s.points
  ⟨xs,shift s.zeroMask b,shift s.threeMask ((b+327)%330),cap xs b⟩

def trim (s : Frame) (b : Nat) (tail : List Nat) : List Nat :=
  let ban := s.zeroMask ||| s.threeMask ||| s.banned
  tail.filter fun y => Nat.gcd (y+330-b) 330 != 1 && !ban.testBit y

def start : Frame :=
  let m := shift 1 3
  ⟨[0,3],m,CliqueGraph.rot m 3,cap [0,3] 0 ||| cap [0,3] 3⟩

def pool : List Nat := trim start 0 (trim start 3 (List.range 330))
def outs : List Nat := pool.filter fun n => n%3 != 0
def ins : List Nat := pool.filter fun n => n%3 == 0

def mask : List Nat → Nat
  | [] => 0
  | n::ns => (1 <<< n) ||| mask ns

def finish (s : Frame) (xs : List Nat) : Nat :=
  if CliqueGraph.board s.points (mask xs) then 1 else 0

def count : Nat := OutsideScan.count advance trim finish 3 start outs ins

end Mod330.OutsideModel
