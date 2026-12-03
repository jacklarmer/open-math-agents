import GlobalPivot
import GridArithmetic
import Stabilizer
import OutsiderCapacity

namespace Mod330

def outsideCount (A : Finset V) : ℕ := (A.filter fun x => x.val % 3 ≠ 0).card

theorem outsideCount_affine (A : Finset V) (u : Vˣ) (t : V) :
    outsideCount (A.map (affineEquiv u t).toEmbedding) =
      (A.filter fun y => y.val % 3 ≠ t.val % 3).card := by
  rw [outsideCount,Finset.filter_map,Finset.card_map]
  congr 1
  ext y
  simp only [Finset.mem_filter,Function.comp_apply,Equiv.coe_toEmbedding]
  apply and_congr_right
  intro _
  change ((u : V)*(y-t)).val % 3 ≠ 0 ↔ _
  rw [ne_eq,unit_mul_mod_zero_iff 3 (by decide),grid_sub_mod_iff t y (by decide)]
  exact not_congr eq_comm

/-- A representative with a least outsider over all admissible recenterings
that preserve the exact outside cardinality. This applies within each of the
registered three-outsider and at-least-four-outsider cases independently. -/
theorem exists_min_outsider_same_count {A : Finset V} (hA : Bad A)
    (heA : (A.filter fun x => x.val % 2 = 0).card ≤ 4) (h3A : (3:V) ∈ A)
    (hmA : CrossGcdMin A 3) :
    ∃ (B : Finset V) (b : V), Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      (3 : V) ∈ B ∧ CrossGcdMin B 3 ∧ outsideCount B = outsideCount A ∧
      b ∈ B ∧ b.val % 3 ≠ 0 ∧ (∀ x ∈ B, x.val % 3 ≠ 0 → b.val ≤ x.val) ∧
      ∀ (t s y : V) (u : Vˣ), t ∈ B → t.val % 2 = 0 → s ∈ B →
        (u : V)*(s-t) = 3 → y ∈ B → ((u : V)*(y-t)).val % 3 ≠ 0 →
        (B.filter fun z => z.val % 3 ≠ t.val % 3).card = outsideCount B →
          b.val ≤ ((u : V)*(y-t)).val := by
  classical
  let P (n : ℕ) : Prop := ∃ (B : Finset V) (b : V), Bad B ∧
    (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧ (3 : V) ∈ B ∧ CrossGcdMin B 3 ∧
    outsideCount B = outsideCount A ∧ b ∈ B ∧ b.val % 3 ≠ 0 ∧ b.val = n
  have hn : 0 < (A.filter fun x => x.val % 3 ≠ 0).card :=
    lt_of_lt_of_le (by decide : 0 < 3) (bad_three_outsiders hA)
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hn
  obtain ⟨hcA,hco⟩ := Finset.mem_filter.mp hc
  have H : ∃ n, P n := ⟨c.val,A,c,hA,heA,h3A,hmA,rfl,hcA,hco,rfl⟩
  obtain ⟨B,b,hB,he,h3,hm,hcount,hb,ho,hval⟩ := Nat.find_spec H
  refine ⟨B,b,hB,he,h3,hm,hcount,hb,ho,?_,?_⟩
  · intro x hx hxo
    rw [hval]
    exact Nat.find_min' H ⟨B,x,hB,he,h3,hm,hcount,hx,hxo,rfl⟩
  · intro t s y u ht heT hs hmap hy hyo hpres
    obtain ⟨hB',he',h3',hm'⟩ := normalized_recenter_even hB he hm ht heT hs hmap
    rw [hval]
    exact Nat.find_min' H ⟨_,_,hB',he',h3',hm',
      (outsideCount_affine B u t).trans (hpres.trans hcount),
      Finset.mem_map.mpr ⟨y,hy,rfl⟩,hyo,rfl⟩

#print axioms outsideCount_affine
#print axioms exists_min_outsider_same_count
end Mod330
