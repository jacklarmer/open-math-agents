import OneRoot
import OutsiderCapacity

namespace Mod330

/-- A least mod-three outsider can be minimized simultaneously over every
affine normalization with the anchors zero and three. -/
theorem exists_affine_min_outsider {A : Finset V} (hA : Bad A) :
    ∃ (B : Finset V) (b : V), Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      (3 : V) ∈ B ∧ CrossGcdMin B 3 ∧ b ∈ B ∧ b.val % 3 ≠ 0 ∧
      (∀ x ∈ B, x.val % 3 ≠ 0 → b.val ≤ x.val) ∧
      ∀ (t s y : V) (u : Vˣ), t ∈ B → t.val % 2 = 0 → s ∈ B →
        (u : V)*(s-t) = 3 → y ∈ B → ((u : V)*(y-t)).val % 3 ≠ 0 →
          b.val ≤ ((u : V)*(y-t)).val := by
  classical
  let P (n : ℕ) : Prop := ∃ (B : Finset V) (b : V), Bad B ∧
    (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧ (3 : V) ∈ B ∧ CrossGcdMin B 3 ∧
    b ∈ B ∧ b.val % 3 ≠ 0 ∧ b.val = n
  obtain ⟨C,hC,heC,h3C,hmC⟩ := exists_bad_three hA
  have hn : 0 < (C.filter fun x => x.val % 3 ≠ 0).card :=
    lt_of_lt_of_le (by decide : 0 < 3) (bad_three_outsiders hC)
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hn
  obtain ⟨hcC,hco⟩ := Finset.mem_filter.mp hc
  have H : ∃ n, P n := ⟨c.val,C,c,hC,heC,h3C,hmC,hcC,hco,rfl⟩
  obtain ⟨B,b,hB,he,h3,hm,hb,ho,hval⟩ := Nat.find_spec H
  refine ⟨B,b,hB,he,h3,hm,hb,ho,?_,?_⟩
  · intro x hx hxo
    rw [hval]
    exact Nat.find_min' H ⟨B,x,hB,he,h3,hm,hx,hxo,rfl⟩
  · intro t s y u ht heT hs hmap hy hyo
    obtain ⟨hB',he',h3',hm'⟩ := normalized_recenter_even hB he hm ht heT hs hmap
    rw [hval]
    exact Nat.find_min' H ⟨_,_,hB',he',h3',hm',Finset.mem_map.mpr ⟨y,hy,rfl⟩,hyo,rfl⟩

#print axioms exists_affine_min_outsider
end Mod330
