import Capacity
import CapacityIff
import RowCount

namespace Mod330.Pruning

def residueCount (rows : List (ℕ × ℕ)) (d r : ℕ) : ℕ :=
  (rows.filter fun z => decide (z.1 % d = r)).length

def limits : List (ℕ × ℕ) := [(110,1), (30,2), (55,2), (15,3), (22,3), (11,4)]

/-- Test the parity normalization and the six residue bounds before adding a row. -/
def eligible (g : ℕ) (rows : List (ℕ × ℕ)) (b : ℕ) : Bool :=
  (if b % 2 = 0 then decide (residueCount rows 2 0 < 4)
   else decide (g ≤ b.gcd 330)) &&
  limits.all (fun p => decide (residueCount rows p.1 (b % p.1) < p.2))

private theorem valid_limits (p : ℕ × ℕ) (hp : p ∈ limits) :
    0 < p.1 ∧ p.1 ∣ 330 ∧ p.1 * ((330 / p.1) / 2 ^ p.2) < 2 ^ (8 - p.2) := by
  simp only [limits, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The six residue classes each admit at most the indicated number of points. -/
theorem bad_residue_bound {A : Finset V} (hA : Bad A) (p : ℕ × ℕ)
    (hp : p ∈ limits) (r : ℕ) : (A.filter fun x => x.val % p.1 = r).card ≤ p.2 := by
  by_contra! hcount
  obtain ⟨hd, hdiv, hnum⟩ := valid_limits p hp
  have h := Mod330Capacity.prefix_overflow_330 A A p.1 r p.2 hA.1
    (fun _ hx => hx) hd hdiv hcount hnum
  exact hA.2.2.2.2 (violation_collision h)

/-- Every fresh member of a normalized bad set passes the Boolean pruning tests. -/
theorem eligible_of_bad {A : Finset V} {b : V} {g : ℕ} {rows : List (ℕ × ℕ)}
    (hA : Bad A) (heven : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (hmin : ∀ x ∈ A, x.val % 2 = 1 → g ≤ x.val.gcd 330)
    (hnodup : (rows.map (fun z => (z.1 : V))).Nodup)
    (hbound : ∀ z ∈ rows, z.1 < 330)
    (hrows : (rows.map (fun z => (z.1 : V))).toFinset ⊆ A)
    (hb : b ∈ A) (hfresh : b ∉ (rows.map (fun z => (z.1 : V))).toFinset) :
    eligible g rows b.val = true := by
  have hmem : ∀ z ∈ rows, z.1 < 330 ∧ (z.1 : V) ∈ A := by
    intro z hz
    exact ⟨hbound z hz, hrows (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩))⟩
  unfold eligible
  apply Bool.and_eq_true_iff.mpr
  constructor
  · split
    next he =>
      apply decide_eq_true
      exact lt_of_lt_of_le
        (row_count_lt_of_fresh (P := fun n => n % 2 = 0) (rows := rows)
          (A := A) (b := b) hnodup hmem hb hfresh he) heven
    next ho =>
      exact decide_eq_true (hmin b hb (by omega))
  · apply List.all_eq_true.mpr
    intro p hp
    apply decide_eq_true
    exact lt_of_lt_of_le
      (row_count_lt_of_fresh (P := fun n => n % p.1 = b.val % p.1) (rows := rows)
        (A := A) (b := b) hnodup hmem hb hfresh rfl)
      (bad_residue_bound hA p hp _)

#print axioms eligible_of_bad

end Mod330.Pruning
