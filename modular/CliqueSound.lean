import FastBits
import CliqueKernel

namespace Mod330.Clique

theorem members_eq_fast (fuel mask : ℕ) : members fuel mask = Fast.members fuel mask := by
  induction fuel generalizing mask with
  | zero => rfl
  | succ k ih => simp only [members,Fast.members,ih]

theorem mem_members {m x k : ℕ} (hm : m < 2^k) (hb : m.testBit x = true) :
    x ∈ members k m := members_eq_fast k m ▸ Fast.mem_members hm hb

theorem bit_neighborsAfter {pool row x y : ℕ}
    (hxy : x < y) (hp : pool.testBit y = true) (he : row.testBit y = true) :
    (neighborsAfter pool row x).testBit y = true := by
  have hn : ¬ y < x+1 := by omega
  simp [neighborsAfter,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_mod_two_pow,hp,he,hn]

theorem neighborsAfter_le (pool row x : ℕ) : neighborsAfter pool row x ≤ pool :=
  Nat.and_le_left

/-- One increasing four-vertex witness with six directed edges suffices.
The adjacency masks may contain arbitrary bits at other vertices. -/
theorem four_of_witness {pool : ℕ} {adj : ℕ → ℕ} {leaf : ℕ → ℕ → ℕ → ℕ → Bool}
    {a b c d : ℕ} (hp : pool < 2^330) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hpa : pool.testBit a = true) (hpb : pool.testBit b = true)
    (hpc : pool.testBit c = true) (hpd : pool.testBit d = true)
    (habEdge : (adj a).testBit b = true) (hacEdge : (adj a).testBit c = true)
    (hadEdge : (adj a).testBit d = true) (hbcEdge : (adj b).testBit c = true)
    (hbdEdge : (adj b).testBit d = true) (hcdEdge : (adj c).testBit d = true)
    (hleaf : leaf a b c d = true) : four pool adj leaf = true := by
  let pa := neighborsAfter pool (adj a) a
  let pab := neighborsAfter pa (adj b) b
  let pabc := neighborsAfter pab (adj c) c
  have hA : pa < 2^330 := (neighborsAfter_le ..).trans_lt hp
  have hAB : pab < 2^330 := (neighborsAfter_le ..).trans_lt hA
  have hABC : pabc < 2^330 := (neighborsAfter_le ..).trans_lt hAB
  have hab' : pa.testBit b = true := bit_neighborsAfter hab hpb habEdge
  have hac' : pa.testBit c = true := bit_neighborsAfter (hab.trans hbc) hpc hacEdge
  have had' : pa.testBit d = true := bit_neighborsAfter (hab.trans (hbc.trans hcd)) hpd hadEdge
  have hbc' : pab.testBit c = true := bit_neighborsAfter hbc hac' hbcEdge
  have hbd' : pab.testBit d = true := bit_neighborsAfter (hbc.trans hcd) had' hbdEdge
  have hcd' : pabc.testBit d = true := bit_neighborsAfter hcd hbd' hcdEdge
  exact List.any_eq_true.mpr ⟨a,mem_members hp hpa,List.any_eq_true.mpr
    ⟨b,mem_members hA hab',List.any_eq_true.mpr
      ⟨c,mem_members hAB hbc',List.any_eq_true.mpr ⟨d,mem_members hABC hcd',hleaf⟩⟩⟩⟩

#print axioms four_of_witness
end Mod330.Clique
