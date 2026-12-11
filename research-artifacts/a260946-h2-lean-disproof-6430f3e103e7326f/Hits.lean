import Card
import Mathlib.Data.ZMod.Basic

namespace A260946

open Finset

def powerHit (p e : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod p)^e = 1

instance (p e : ℕ) (t : ℕ × ℕ × ℕ) : Decidable (powerHit p e t) :=
  inferInstanceAs (Decidable ((_ : ZMod p) = _))

def subgroupHits (p e : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triples p).filter (powerHit p e)

private def witnesses : Finset (ℕ × ℕ × ℕ) :=
  {(310,744,806), (585,4368,4407), (900,1088,1412), (1080,5346,5454),
   (1545,5192,5417), (1608,9581,9715), (2553,5896,6425), (2700,7257,7743),
   (2754,3672,4590), (3332,7749,8435), (3724,9243,9965)}

private theorem witness_count : witnesses.card = 11 := by decide +kernel

private theorem witness_test : ∀ t ∈ witnesses,
    (t.1 < 12437 ∧ t.2.1 < 12437 ∧ t.2.2 < 12437) ∧
    (0 < t.1 ∧ t.1 < t.2.1 ∧ t.1^2 + t.2.1^2 = t.2.2^2) ∧ powerHit 12437 4 t := by
  decide +kernel

private theorem mem_triples_of_bounds {p : ℕ} {t : ℕ × ℕ × ℕ}
    (bounds : t.1 < p ∧ t.2.1 < p ∧ t.2.2 < p)
    (triangle : 0 < t.1 ∧ t.1 < t.2.1 ∧ t.1^2 + t.2.1^2 = t.2.2^2) :
    t ∈ triples p := by
  unfold triples
  apply mem_filter.mpr
  exact ⟨by simpa only [mem_product, mem_range] using bounds, triangle⟩

attribute [local irreducible] triples witnesses

private theorem witness_in {t : ℕ × ℕ × ℕ} (ht : t ∈ witnesses) :
    t ∈ subgroupHits 12437 4 := by
  have h := witness_test t ht
  unfold subgroupHits
  exact mem_filter.mpr ⟨mem_triples_of_bounds (p := 12437) (t := t) h.1 h.2.1, h.2.2⟩

theorem eleven_hits : 11 ≤ (subgroupHits 12437 4).card :=
  witness_count.symm.le.trans (card_le_card (fun _ ht => witness_in ht))

end A260946

#print axioms A260946.eleven_hits
